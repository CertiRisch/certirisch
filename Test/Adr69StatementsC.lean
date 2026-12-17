import Risch.Analytic.Rioboo
import Risch.Analytic.FloorForm
import Risch.Analytic.Improper
import Risch.Analytic.RiobooCheck
import Risch.Analytic.HypAlong
import Risch.Analytic.RiobooTrigQ
import Risch.Analytic.TrigRoutedX
import Risch.Analytic.RiobooHalfQ
import Risch.Analytic.RiobooCheckK
import Risch.Analytic.TrigCellQ
import Risch.Analytic.G0Cross

/-!
# ADR 0069's signed-off statements: stages A6e-1, A6d-2, R2-H, R2-K, U4 and A6e-2

Split from `Test/Adr69Statements.lean` (lead, 2026-12-17: every statement script well under 75% of its step limit,
ADR 0069 §29.13). The block below moved unchanged, in the namespace `Adr69Check` it had there. Negative controls, and
the path-test statement check: `scripts/test_adr69c_statements.py`. Docstrings are not compared.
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

namespace Adr69Check

open Polynomial Filter Topology
open scoped Differential
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d
  Risch.Analytic.A6r Risch.Build Risch.Interval

-- ADR 0069 stage A6e-1 (§18)
-- D-L, D-F, D-H: bodies (A6e-1, signed off 2026-12-15, §18.11)
open Risch.Analytic.A6e in
example (V : ℂ → ℂ) (T : LTerms) (J : Set ℝ) :
    exclLF V T J = {t ∈ J | ¬ AnalyticAt ℂ V t ∨ ∃ cu ∈ T, ¬ AnalyticAt ℂ cu.2 t ∨ cu.2 t = 0} := rfl
open Risch.Analytic.A6e in
example (T : LTerms) (J Z : Set ℝ) (ℓ : ℕ → ℝ → ℂ) :
    ContLogLF T J Z ℓ = ∀ i < T.length, ContinuousOn (ℓ i) (J \ Z) ∧
      ∀ t ∈ J \ Z, Complex.exp (ℓ i t) = (T.getD i (0, 0)).2 t := rfl
open Risch.Analytic.A6e in
example (V : ℂ → ℂ) (T : LTerms) (ℓ : ℕ → ℝ → ℂ) (t : ℝ) :
    antiLF V T ℓ t = V t + ∑ i ∈ Finset.range T.length, (T.getD i (0, 0)).1 * ℓ i t := rfl
open Risch.Analytic.A6e in
example (T : LTerms) : jumpLF T = AddSubgroup.closure {w | ∃ cu ∈ T, w = 2 * Real.pi * Complex.I * cu.1} := rfl
open Risch.Analytic.A6e in
example (a : Lvl 0) : lvlFn a = AC1.ratFnC (show Frac ℚ from a).1 := rfl
open Risch.Analytic.A6e in
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) (a : LvlK k 0) (z : ℂ) :
    lvlKFn σ a z = (CompPoly.CPolynomial.toPoly (show Frac k from a).1.num).eval₂ σ z /
      (CompPoly.CPolynomial.toPoly (show Frac k from a).1.den).eval₂ σ z := rfl
open Risch.Analytic.A6e in
example (rs : RootSumX 0) (α z : ℂ) :
    rootFn rs α z = ∑ k ∈ Finset.range ((CompPoly.CPolynomial.toPoly rs.S).natDegree + 1),
      lvlFn ((CompPoly.CPolynomial.toPoly rs.S).coeff k) z * α ^ k := rfl
open Risch.Analytic.A6e in
example {g : Lvl 0} (c : TowerIntegralCert Tower.base g) :
    baseTerms c = c.logs.map (fun cu => (((cu.1 : ℚ) : ℂ), lvlFn cu.2)) ++
      c.roots.flatMap fun rs => (rootsC rs).toList.map fun α => (α, rootFn rs α) := rfl
open Risch.Analytic.A6e in
example (P : Lvl 0) (J : Set ℝ) (Y : ℂ → ℂ) :
    HypAlong P J Y = ∀ t ∈ J, AnalyticAt ℂ Y t ∧ ∀ᶠ z in 𝓝 (t : ℂ), Y z ^ 2 = lvlFn P z := rfl
open Risch.Analytic.A6e in
example (inp : Risch.Hyp.HypInput) (Y : ℂ → ℂ) (z : ℂ) :
    hypSrcFn inp Y z = inp.src.eval z (Y z) (fun _ => 0) := rfl
open Risch.Analytic.A6e Risch.Hyp.EvenPart in
example {inp : Risch.Hyp.HypInput} (f : HypFull inp) (Y : ℂ → ℂ) (z : ℂ) :
    hypV f Y z = lvlFn f.base.v z + lvlFn f.odd z * Y z ∧ hypTerms f = baseTerms f.base := ⟨rfl, rfl⟩
open Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {inp : Risch.Hyp.HypInput} (f : HypBFull inp) (Y : ℂ → ℂ) (z : ℂ) :
    hypBV f Y z = lvlFn f.base.v z + lvlFn f.w z * Y z ∧
    hypBTerms f Y = baseTerms f.base ++ (nzB f.logs).flatMap fun l =>
      [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a z + lvlFn l.b z * Y z),
       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a z - lvlFn l.b z * Y z)] := ⟨rfl, rfl⟩
open Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : Risch.Hyp.HypInput}
    (f : HypKFull k inp) (Y : ℂ → ℂ) (z : ℂ) :
    hypKV σ f Y z = lvlFn f.base.v z + lvlKFn σ f.w z * Y z ∧
    hypKTerms σ f Y = baseTerms f.base ++ (nzK f.logs).flatMap fun l =>
      [(σ l.c, fun z => lvlKFn σ l.a z + lvlKFn σ l.b z * Y z),
       (-σ l.c, fun z => lvlKFn σ l.a z - lvlKFn σ l.b z * Y z)] := ⟨rfl, rfl⟩
open Risch.Analytic.A6e in
example (J : Set ℝ) (g V : ℂ → ℂ) (T : LTerms) :
    FormB J g V T = let Z := exclLF V T J
      ((∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (g t) t) ∧
        ∀ ℓ, ContLogLF T J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - antiLF V T ℓ y = F t - antiLF V T ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z, (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T) := rfl

-- logForm_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem logForm_along :
    ∀ {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {g V : ℂ → ℂ} {T : LTerms}
    (hg : ∀ t ∈ J, AnalyticAt ℂ g t) (hV : ∀ t ∈ J, MeromorphicAt V t)
    (hU : ∀ cu ∈ T, ∀ t ∈ J, MeromorphicAt cu.2 t ∧ meromorphicOrderAt cu.2 t ≠ ⊤)
    (hid : ∀ t ∈ J, g =ᶠ[𝓝[≠] (t : ℂ)] fun z => deriv V z + (T.map fun cu => cu.1 * logDeriv cu.2 z).sum),
      let Z := exclLF V T J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (g t) t) ∧
        ∀ ℓ, ContLogLF T J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t, F y - antiLF V T ℓ y = F t - antiLF V T ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF V T ℓ t₂) - (F t₁ - antiLF V T ℓ t₁) ∈ jumpLF T :=
  @_root_.Risch.Analytic.A6e.logForm_along
example : type_of% @logForm_along = type_of% @_root_.Risch.Analytic.A6e.logForm_along := rfl
#same_binders logForm_along _root_.Risch.Analytic.A6e.logForm_along

-- contLogLF_exists
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem contLogLF_exists :
    ∀ {J : Set ℝ} (hJo : IsOpen J) (V : ℂ → ℂ) (T : LTerms),
      ∃ ℓ, ContLogLF T J (exclLF V T J) ℓ :=
  @_root_.Risch.Analytic.A6e.contLogLF_exists
example : type_of% @contLogLF_exists = type_of% @_root_.Risch.Analytic.A6e.contLogLF_exists := rfl
#same_binders contLogLF_exists _root_.Risch.Analytic.A6e.contLogLF_exists

-- hyp_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_along :
    ∀ (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      let Z := exclLF (hypV f Y) (hypTerms f) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypTerms f) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypV f Y) (hypTerms f) ℓ y = F t - antiLF (hypV f Y) (hypTerms f) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypV f Y) (hypTerms f) ℓ t₂) - (F t₁ - antiLF (hypV f Y) (hypTerms f) ℓ t₁) ∈
              jumpLF (hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_along
example : type_of% @hyp_along = type_of% @_root_.Risch.Analytic.A6e.hyp_along := rfl
#same_binders hyp_along _root_.Risch.Analytic.A6e.hyp_along

-- hypB_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_along :
    ∀ (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      let Z := exclLF (hypBV f Y) (hypBTerms f Y) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypBTerms f Y) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypBV f Y) (hypBTerms f Y) ℓ y = F t - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₂) -
              (F t₁ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₁) ∈ jumpLF (hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_along
example : type_of% @hypB_along = type_of% @_root_.Risch.Analytic.A6e.hypB_along := rfl
#same_binders hypB_along _root_.Risch.Analytic.A6e.hypB_along

-- hypK_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_along :
    ∀ {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput) {f : HypKFull (QF d) inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      let Z := exclLF (hypKV σ f Y) (hypKTerms σ f Y) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypKTerms σ f Y) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ y = F t - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₂) -
              (F t₁ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₁) ∈ jumpLF (hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_along
example : type_of% @hypK_along = type_of% @_root_.Risch.Analytic.A6e.hypK_along := rfl
#same_binders hypK_along _root_.Risch.Analytic.A6e.hypK_along

-- hyp_along6
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_along6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypV f Y) (hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_along6
example : type_of% @hyp_along6 = type_of% @_root_.Risch.Analytic.A6e.hyp_along6 := rfl
#same_binders hyp_along6 _root_.Risch.Analytic.A6e.hyp_along6

-- hypB_along6
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_along6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypBV f Y) (hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_along6
example : type_of% @hypB_along6 = type_of% @_root_.Risch.Analytic.A6e.hypB_along6 := rfl
#same_binders hypB_along6 _root_.Risch.Analytic.A6e.hypB_along6

-- hypK_along6
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_along6 :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong (nq.q.toHyp s).P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (nq.q.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (nq.q.toHyp s) Y) (hypKV σ f Y) (hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_along6
example : type_of% @hypK_along6 = type_of% @_root_.Risch.Analytic.A6e.hypK_along6 := rfl
#same_binders hypK_along6 _root_.Risch.Analytic.A6e.hypK_along6

-- hyp_along6_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_along6_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypTerms f, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (p.toHyp s) Y) (hypV f Y) (hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_along6_base
example : type_of% @hyp_along6_base = type_of% @_root_.Risch.Analytic.A6e.hyp_along6_base := rfl
#same_binders hyp_along6_base _root_.Risch.Analytic.A6e.hyp_along6_base

-- hypB_along6_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_along6_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypBTerms f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (p.toHyp s) Y) (hypBV f Y) (hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_along6_base
example : type_of% @hypB_along6_base = type_of% @_root_.Risch.Analytic.A6e.hypB_along6_base := rfl
#same_binders hypB_along6_base _root_.Risch.Analytic.A6e.hypB_along6_base

-- hypK_along6_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_along6_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong (p.toHyp s).P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn (p.toHyp s) Y) t)
    (hnz : ∀ cu ∈ hypKTerms σ f Y, ∀ t ∈ J, ∃ᶠ z in 𝓝[≠] (t : ℂ), cu.2 z ≠ 0),
      FormB J (hypSrcFn (p.toHyp s) Y) (hypKV σ f Y) (hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_along6_base
example : type_of% @hypK_along6_base = type_of% @_root_.Risch.Analytic.A6e.hypK_along6_base := rfl
#same_binders hypK_along6_base _root_.Risch.Analytic.A6e.hypK_along6_base

-- hyp_bridge_evX
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_bridge_evX :
    ∀ {L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X),
      ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∃ R : HypRealization (p.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧ ((R.srcVal : K) : L) = e.eval S X :=
  @_root_.Risch.Analytic.A6e.hyp_bridge_evX
example : type_of% @hyp_bridge_evX = type_of% @_root_.Risch.Analytic.A6e.hyp_bridge_evX := rfl
#same_binders hyp_bridge_evX _root_.Risch.Analytic.A6e.hyp_bridge_evX

-- hyp_bridge_norm_evX
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_bridge_norm_evX :
    ∀ {L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X),
      ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∃ R : HypRealization (nq.q.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
          ((R.srcVal : K) : L) = e.eval S X :=
  @_root_.Risch.Analytic.A6e.hyp_bridge_norm_evX
example : type_of% @hyp_bridge_norm_evX = type_of% @_root_.Risch.Analytic.A6e.hyp_bridge_norm_evX := rfl
#same_binders hyp_bridge_norm_evX _root_.Risch.Analytic.A6e.hyp_bridge_norm_evX

-- hypK_bridge_evX
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_bridge_evX :
    ∀ {L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] {e : Expr} {p : XYProblem} (hp : toXY e = some p) (hk : p.kind = .g0)
    (hn : p.n = 2) (s : HypStored) (o : HypKOffer) (hsrc : checkSrcH (p.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X),
      ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∃ R : HypRealizationK (QF o.d) (p.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
          ((R.srcVal : K) : L) = e.eval S X :=
  @_root_.Risch.Analytic.A6e.hypK_bridge_evX
example : type_of% @hypK_bridge_evX = type_of% @_root_.Risch.Analytic.A6e.hypK_bridge_evX := rfl
#same_binders hypK_bridge_evX _root_.Risch.Analytic.A6e.hypK_bridge_evX

-- hypK_bridge_norm_evX
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_bridge_norm_evX :
    ∀ {L : Type} [Field L] [Differential L] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] [Algebra C L] {e : Expr} {p : XYProblem} (hp : toXY e = some p) {nq : NormProblem}
    (hq : normXY p = some nq) (s : HypStored) (o : HypKOffer)
    (hsrc : checkSrcH (nq.q.toHyp s) = true)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0)
    (hC : ∀ y : L, y′ = 0 → y ∈ (algebraMap C L).range) (S : ExpLog L) (X : L) (hX : X′ = 1)
    (hgen : IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval S X}) = ⊤)
    (hdef : e.Defined S X),
      ∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
        letI : Differential K := restrictDifferential K hK
        ∃ R : HypRealizationK (QF o.d) (nq.q.toHyp s) C K, ((R.ev (Lvl.x 0) : K) : L) = X ∧
          ((R.srcVal : K) : L) = e.eval S X :=
  @_root_.Risch.Analytic.A6e.hypK_bridge_norm_evX
example : type_of% @hypK_bridge_norm_evX = type_of% @_root_.Risch.Analytic.A6e.hypK_bridge_norm_evX := rfl
#same_binders hypK_bridge_norm_evX _root_.Risch.Analytic.A6e.hypK_bridge_norm_evX

-- hyp_hnz
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_hnz :
    ∀ (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f),
      ∀ cu ∈ hypTerms f, ∀ z : ℂ, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 :=
  @_root_.Risch.Analytic.A6e.hyp_hnz
example : type_of% @hyp_hnz = type_of% @_root_.Risch.Analytic.A6e.hyp_hnz := rfl
#same_binders hyp_hnz _root_.Risch.Analytic.A6e.hyp_hnz

-- hypB_hnz
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_hnz :
    ∀ (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {Y : ℂ → ℂ} {z : ℂ}
    (hYa : AnalyticAt ℂ Y z) (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w),
      ∀ cu ∈ hypBTerms f Y, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 :=
  @_root_.Risch.Analytic.A6e.hypB_hnz
example : type_of% @hypB_hnz = type_of% @_root_.Risch.Analytic.A6e.hypB_hnz := rfl
#same_binders hypB_hnz _root_.Risch.Analytic.A6e.hypB_hnz

-- hypK_hnz
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_hnz :
    ∀ {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput)
    {f : HypKFull (QF d) inp} (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ)
    {Y : ℂ → ℂ} {z : ℂ} (hYa : AnalyticAt ℂ Y z) (hsq : ∀ᶠ w in 𝓝 z, Y w ^ 2 = lvlFn inp.P w),
      ∀ cu ∈ hypKTerms σ f Y, ∃ᶠ w in 𝓝[≠] z, cu.2 w ≠ 0 :=
  @_root_.Risch.Analytic.A6e.hypK_hnz
example : type_of% @hypK_hnz = type_of% @_root_.Risch.Analytic.A6e.hypK_hnz := rfl
#same_binders hypK_hnz _root_.Risch.Analytic.A6e.hypK_hnz

-- hyp_along'
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_along' :
    ∀ (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y) (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t),
      let Z := exclLF (hypV f Y) (hypTerms f) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypTerms f) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypV f Y) (hypTerms f) ℓ y = F t - antiLF (hypV f Y) (hypTerms f) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypV f Y) (hypTerms f) ℓ t₂) - (F t₁ - antiLF (hypV f Y) (hypTerms f) ℓ t₁) ∈
              jumpLF (hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_along'
example : type_of% @hyp_along' = type_of% @_root_.Risch.Analytic.A6e.hyp_along' := rfl
#same_binders hyp_along' _root_.Risch.Analytic.A6e.hyp_along'

-- hypB_along'
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_along' :
    ∀ (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert) (inp : HypInput)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) {J : Set ℝ} (hJo : IsOpen J)
    (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t),
      let Z := exclLF (hypBV f Y) (hypBTerms f Y) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypBTerms f Y) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypBV f Y) (hypBTerms f Y) ℓ y = F t - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₂) -
              (F t₁ - antiLF (hypBV f Y) (hypBTerms f Y) ℓ t₁) ∈ jumpLF (hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_along'
example : type_of% @hypB_along' = type_of% @_root_.Risch.Analytic.A6e.hypB_along' := rfl
#same_binders hypB_along' _root_.Risch.Analytic.A6e.hypB_along'

-- hypK_along'
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_along' :
    ∀ {d : ℚ} [Fact (¬ IsSquare d)] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK (QF d))) (inp : HypInput)
    {f : HypKFull (QF d) inp} (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (σ : QF d →+* ℂ)
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J) {Y : ℂ → ℂ} (hY : HypAlong inp.P J Y)
    (hsrc : ∀ t ∈ J, AnalyticAt ℂ (hypSrcFn inp Y) t),
      let Z := exclLF (hypKV σ f Y) (hypKTerms σ f Y) J
      (∀ x ∈ J, ∀ᶠ s in 𝓝[≠] x, s ∉ Z) ∧
      ∃ F : ℝ → ℂ, (∀ t ∈ J, HasDerivAt F (hypSrcFn inp Y t) t) ∧
        ∀ ℓ, ContLogLF (hypKTerms σ f Y) J Z ℓ →
          (∀ t ∈ J \ Z, ∀ᶠ y in 𝓝 t,
            F y - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ y = F t - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t) ∧
          ∀ t₁ ∈ J \ Z, ∀ t₂ ∈ J \ Z,
            (F t₂ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₂) -
              (F t₁ - antiLF (hypKV σ f Y) (hypKTerms σ f Y) ℓ t₁) ∈ jumpLF (hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_along'
example : type_of% @hypK_along' = type_of% @_root_.Risch.Analytic.A6e.hypK_along' := rfl
#same_binders hypK_along' _root_.Risch.Analytic.A6e.hypK_along'

-- ADR 0069 stage A6e-1: A6e-E′ and A6e-RE (§19.3, §19.5)
-- A6e-E′/A6e-RE's conclusions (ADR 0069 §19.3, signed off §19.5)
open Risch.Analytic.A6e Risch.Interval in
example (inp : Risch.Hyp.HypInput) (e : Risch.Build.Expr) (J : Set ℝ) :
    EAlong inp e J = ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ ∀ t ∈ J, AnalyticAt ℂ (cval (toK e)) t ∧
      hypSrcFn inp Y =ᶠ[𝓝[≠] (t : ℂ)] cval (toK e) ∧ cval (toK e) t = (realValAt t e : ℂ) := rfl
open Risch.Analytic.A6e Risch.Interval in
example (inp : Risch.Hyp.HypInput) (e : Risch.Build.Expr) (J : Set ℝ) (VT : (ℂ → ℂ) → (ℂ → ℂ) × LTerms) :
    RAlong inp e J VT = ∃ Y : ℂ → ℂ, HypAlong inp.P J Y ∧ (∀ t ∈ J, cval (toK e) t = (realValAt t e : ℂ)) ∧
      FormB J (cval (toK e)) (VT Y).1 (VT Y).2 := rfl

-- hyp_e_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_e_along :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      EAlong (nq.q.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hyp_e_along
example : type_of% @hyp_e_along = type_of% @_root_.Risch.Analytic.A6e.hyp_e_along := rfl
#same_binders hyp_e_along _root_.Risch.Analytic.A6e.hyp_e_along

-- hypB_e_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_e_along :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      EAlong (nq.q.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hypB_e_along
example : type_of% @hypB_e_along = type_of% @_root_.Risch.Analytic.A6e.hypB_e_along := rfl
#same_binders hypB_e_along _root_.Risch.Analytic.A6e.hypB_e_along

-- hypK_e_along
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_e_along :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      EAlong (nq.q.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hypK_e_along
example : type_of% @hypK_e_along = type_of% @_root_.Risch.Analytic.A6e.hypK_e_along := rfl
#same_binders hypK_e_along _root_.Risch.Analytic.A6e.hypK_e_along

-- hyp_e_along_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_e_along_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      EAlong (p.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hyp_e_along_base
example : type_of% @hyp_e_along_base = type_of% @_root_.Risch.Analytic.A6e.hyp_e_along_base := rfl
#same_binders hyp_e_along_base _root_.Risch.Analytic.A6e.hyp_e_along_base

-- hypB_e_along_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_e_along_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      EAlong (p.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hypB_e_along_base
example : type_of% @hypB_e_along_base = type_of% @_root_.Risch.Analytic.A6e.hypB_e_along_base := rfl
#same_binders hypB_e_along_base _root_.Risch.Analytic.A6e.hypB_e_along_base

-- hypK_e_along_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_e_along_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      EAlong (p.toHyp s) e J :=
  @_root_.Risch.Analytic.A6e.hypK_e_along_base
example : type_of% @hypK_e_along_base = type_of% @_root_.Risch.Analytic.A6e.hypK_e_along_base := rfl
#same_binders hypK_e_along_base _root_.Risch.Analytic.A6e.hypK_e_along_base

-- hyp_e_formB
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_e_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hyp p hp nq hq s r))))
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlong (nq.q.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_e_formB
example : type_of% @hyp_e_formB = type_of% @_root_.Risch.Analytic.A6e.hyp_e_formB := rfl
#same_binders hyp_e_formB _root_.Risch.Analytic.A6e.hyp_e_formB

-- hypB_e_formB
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_e_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypB p hp nq hq s r))))
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlong (nq.q.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_e_formB
example : type_of% @hypB_e_formB = type_of% @_root_.Risch.Analytic.A6e.hypB_e_formB := rfl
#same_binders hypB_e_formB _root_.Risch.Analytic.A6e.hypB_e_formB

-- hypK_e_formB
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_e_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.hypK p hp nq hq s o r))))
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (nq.q.toHyp s).P) t ∧ lvlFn (nq.q.toHyp s).P t ≠ 0),
      RAlong (nq.q.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_e_formB
example : type_of% @hypK_e_formB = type_of% @_root_.Risch.Analytic.A6e.hypK_e_formB := rfl
#same_binders hypK_e_formB _root_.Risch.Analytic.A6e.hypK_e_formB

-- hyp_e_formB_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hyp_e_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.base (.hyp p hp hk' hn s r))))))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlong (p.toHyp s) e J fun Y => (hypV f Y, hypTerms f) :=
  @_root_.Risch.Analytic.A6e.hyp_e_formB_base
example : type_of% @hyp_e_formB_base = type_of% @_root_.Risch.Analytic.A6e.hyp_e_formB_base := rfl
#same_binders hyp_e_formB_base _root_.Risch.Analytic.A6e.hyp_e_formB_base

-- hypB_e_formB_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypB_e_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypB p hp hk' hn s r)))))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f) {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlong (p.toHyp s) e J fun Y => (hypBV f Y, hypBTerms f Y) :=
  @_root_.Risch.Analytic.A6e.hypB_e_formB_base
example : type_of% @hypB_e_formB_base = type_of% @_root_.Risch.Analytic.A6e.hypB_e_formB_base := rfl
#same_binders hypB_e_formB_base _root_.Risch.Analytic.A6e.hypB_e_formB_base

-- hypK_e_formB_base
open Risch.Analytic.A6e Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.G0F.Route Risch.GCRoute in
theorem hypK_e_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s))
    (hr : routeExpr6 pr pr2 prF prG e = .base (.base (.base (.base (.hypK p hp hk' hn s o r)))))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {J : Set ℝ}
    (hJo : IsOpen J) (hJc : IsPreconnected J) (hcond : ∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t)
    (hP : ∀ t ∈ J, AnalyticAt ℂ (lvlFn (p.toHyp s).P) t ∧ lvlFn (p.toHyp s).P t ≠ 0),
      RAlong (p.toHyp s) e J fun Y => (hypKV σ f Y, hypKTerms σ f Y) :=
  @_root_.Risch.Analytic.A6e.hypK_e_formB_base
example : type_of% @hypK_e_formB_base = type_of% @_root_.Risch.Analytic.A6e.hypK_e_formB_base := rfl
#same_binders hypK_e_formB_base _root_.Risch.Analytic.A6e.hypK_e_formB_base

-- ADR 0069 stage A6d-2 (§22.4–§22.5, signed off 2026-12-16; amended with `hbr`, §22.11)
-- radDeg, D-HXA, D-FX0, D-FX: bodies (A6d-2, signed off 2026-12-16, §22.5)
open Risch.Analytic.A6d2 in
example (P : Lvl 0) : radDeg P = (CompPoly.CPolynomial.toPoly (show Frac ℚ from P).1.num).natDegree := rfl
open Risch.Analytic.A6d2 Risch.Analytic.A6e in
example (q : ℚ) (P : Lvl 0) (I : Set ℝ) (W : ℂ → ℂ) :
    HypAlongX q P I W = ∀ x ∈ I, AnalyticAt ℂ W x ∧
      ∀ᶠ z in 𝓝[≠] (x : ℂ), W z ^ 2 = Complex.cos (q * z / 2) ^ radDeg P * lvlFn P (tauq q z) := rfl
open Risch.Analytic.A6d2 in
example (q : ℚ) (P : Lvl 0) (W : ℂ → ℂ) (z : ℂ) :
    yX q P W z = W z / Complex.cos (q * z / 2) ^ (radDeg P / 2) := rfl
open Risch.Analytic.A6d2 Risch.Analytic.A6e in
example (q : ℚ) (T : LTerms) : termsX q T = T.map fun cu => (cu.1, cu.2 ∘ tauq q) := rfl
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Hyp.EvenPart in
example {inp : Risch.Hyp.HypInput} (f : HypFull inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) :
    hypVX f q W z = lvlFn f.base.v (tauq q z) + lvlFn f.odd (tauq q z) * yX q inp.P W z ∧
      hypTermsX f q = termsX q (hypTerms f) := ⟨rfl, rfl⟩
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {inp : Risch.Hyp.HypInput} (f : HypBFull inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) :
    hypBVX f q W z = lvlFn f.base.v (tauq q z) + lvlFn f.w (tauq q z) * yX q inp.P W z ∧
    hypBTermsX f q W = termsX q (baseTerms f.base) ++ (nzB f.logs).flatMap fun l =>
      [(((l.c : ℚ) : ℂ), fun z => lvlFn l.a (tauq q z) + lvlFn l.b (tauq q z) * yX q inp.P W z),
       (-((l.c : ℚ) : ℂ), fun z => lvlFn l.a (tauq q z) - lvlFn l.b (tauq q z) * yX q inp.P W z)] := ⟨rfl, rfl⟩
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Hyp.EvenPart Risch.Analytic.Alg in
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (σ : k →+* ℂ) {inp : Risch.Hyp.HypInput}
    (f : HypKFull k inp) (q : ℚ) (W : ℂ → ℂ) (z : ℂ) :
    hypKVX σ f q W z = lvlFn f.base.v (tauq q z) + lvlKFn σ f.w (tauq q z) * yX q inp.P W z ∧
    hypKTermsX σ f q W = termsX q (baseTerms f.base) ++ (nzK f.logs).flatMap fun l =>
      [(σ l.c, fun z => lvlKFn σ l.a (tauq q z) + lvlKFn σ l.b (tauq q z) * yX q inp.P W z),
       (-σ l.c, fun z => lvlKFn σ l.a (tauq q z) - lvlKFn σ l.b (tauq q z) * yX q inp.P W z)] := ⟨rfl, rfl⟩

-- trig_pullback_gen
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_pullback_gen :
    ∀ (e : ExprK QI) (p : TrigProblem) (hp : toTrig e = some p) {x : ℝ}
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain (x : ℂ)) (hk : KHypsK e x L D)
    (hcos : Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hbr : ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      cvalL L e =ᶠ[𝓝 (x : ℂ)] fun z => cval (toK p.et) (tauq p.q z) * deriv (tauq p.q) z :=
  @_root_.Risch.Analytic.A6d2.trig_pullback_gen
example : type_of% @trig_pullback_gen = type_of% @_root_.Risch.Analytic.A6d2.trig_pullback_gen := rfl
#same_binders trig_pullback_gen _root_.Risch.Analytic.A6d2.trig_pullback_gen

-- trig_hyp_formB
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hyp_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r) {f : HypFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypV f Y ∘ tauq p.q) (termsX p.q (hypTerms f)) :=
  @_root_.Risch.Analytic.A6d2.trig_hyp_formB
example : type_of% @trig_hyp_formB = type_of% @_root_.Risch.Analytic.A6d2.trig_hyp_formB := rfl
#same_binders trig_hyp_formB _root_.Risch.Analytic.A6d2.trig_hyp_formB

-- trig_hypB_formB
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypB_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r) {f : HypBFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypBV f Y ∘ tauq p.q) (termsX p.q (hypBTerms f Y)) :=
  @_root_.Risch.Analytic.A6d2.trig_hypB_formB
example : type_of% @trig_hypB_formB = type_of% @_root_.Risch.Analytic.A6d2.trig_hypB_formB := rfl
#same_binders trig_hypB_formB _root_.Risch.Analytic.A6d2.trig_hypB_formB

-- trig_hypK_formB
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypK_formB :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r) {f : HypKFull (QF o.d) (nq.q.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (nq.q.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypKV σ f Y ∘ tauq p.q) (termsX p.q (hypKTerms σ f Y)) :=
  @_root_.Risch.Analytic.A6d2.trig_hypK_formB
example : type_of% @trig_hypK_formB = type_of% @_root_.Risch.Analytic.A6d2.trig_hypK_formB := rfl
#same_binders trig_hypK_formB _root_.Risch.Analytic.A6d2.trig_hypK_formB

-- trig_hyp_formB_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hyp_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.hyp pE hpE hk' hn s r))) {f : HypFull (pE.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (pE.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypV f Y ∘ tauq p.q) (termsX p.q (hypTerms f)) :=
  @_root_.Risch.Analytic.A6d2.trig_hyp_formB_base
example : type_of% @trig_hyp_formB_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hyp_formB_base := rfl
#same_binders trig_hyp_formB_base _root_.Risch.Analytic.A6d2.trig_hyp_formB_base

-- trig_hypB_formB_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypB_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r)) {f : HypBFull (pE.toHyp s)}
    (hf : r.fullCert = some f) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (pE.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypBV f Y ∘ tauq p.q) (termsX p.q (hypBTerms f Y)) :=
  @_root_.Risch.Analytic.A6d2.trig_hypB_formB_base
example : type_of% @trig_hypB_formB_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hypB_formB_base := rfl
#same_binders trig_hypB_formB_base _root_.Risch.Analytic.A6d2.trig_hypB_formB_base

-- trig_hypK_formB_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypK_formB_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r)) {f : HypKFull (QF o.d) (pE.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) {I : Set ℝ} (hIo : IsOpen I) (hIc : IsPreconnected I)
    (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ I, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ Y : ℂ → ℂ, HypAlong (pE.toHyp s).P ((fun x => Real.tan (p.q * x / 2)) '' I) Y ∧
        FormB I (cvalL L e) (hypKV σ f Y ∘ tauq p.q) (termsX p.q (hypKTerms σ f Y)) :=
  @_root_.Risch.Analytic.A6d2.trig_hypK_formB_base
example : type_of% @trig_hypK_formB_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hypK_formB_base := rfl
#same_binders trig_hypK_formB_base _root_.Risch.Analytic.A6d2.trig_hypK_formB_base

-- trig_hyp_formBX
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hyp_formBX :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hyp pE hpE nq hq s r) {f : HypFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) (hEven : Even (radDeg (nq.q.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (nq.q.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypVX f p.q W) (hypTermsX f p.q) :=
  @_root_.Risch.Analytic.A6d2.trig_hyp_formBX
example : type_of% @trig_hyp_formBX = type_of% @_root_.Risch.Analytic.A6d2.trig_hyp_formBX := rfl
#same_binders trig_hyp_formBX _root_.Risch.Analytic.A6d2.trig_hyp_formBX

-- trig_hypB_formBX
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypB_formBX :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (r : HypBResult (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypB pE hpE nq hq s r) {f : HypBFull (nq.q.toHyp s)}
    (hf : r.fullCert = some f) (hEven : Even (radDeg (nq.q.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (nq.q.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypBVX f p.q W) (hypBTermsX f p.q W) :=
  @_root_.Risch.Analytic.A6d2.trig_hypB_formBX
example : type_of% @trig_hypB_formBX = type_of% @_root_.Risch.Analytic.A6d2.trig_hypB_formBX := rfl
#same_binders trig_hypB_formBX _root_.Risch.Analytic.A6d2.trig_hypB_formBX

-- trig_hypK_formBX
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypK_formBX :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (nq : NormProblem)
    (hq : normXY pE = some nq) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .hypK pE hpE nq hq s o r) {f : HypKFull (QF o.d) (nq.q.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) (hEven : Even (radDeg (nq.q.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (nq.q.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (nq.q.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypKVX σ f p.q W) (hypKTermsX σ f p.q W) :=
  @_root_.Risch.Analytic.A6d2.trig_hypK_formBX
example : type_of% @trig_hypK_formBX = type_of% @_root_.Risch.Analytic.A6d2.trig_hypK_formBX := rfl
#same_binders trig_hypK_formBX _root_.Risch.Analytic.A6d2.trig_hypK_formBX

-- trig_hyp_formBX_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hyp_formBX_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.hyp pE hpE hk' hn s r))) {f : HypFull (pE.toHyp s)}
    (hf : r.fullCert = some f) (hEven : Even (radDeg (pE.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (pE.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypVX f p.q W) (hypTermsX f p.q) :=
  @_root_.Risch.Analytic.A6d2.trig_hyp_formBX_base
example : type_of% @trig_hyp_formBX_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hyp_formBX_base := rfl
#same_binders trig_hyp_formBX_base _root_.Risch.Analytic.A6d2.trig_hyp_formBX_base

-- trig_hypB_formBX_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypB_formBX_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (r : HypBResult (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypB pE hpE hk' hn s r)) {f : HypBFull (pE.toHyp s)}
    (hf : r.fullCert = some f) (hEven : Even (radDeg (pE.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (pE.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypBVX f p.q W) (hypBTermsX f p.q W) :=
  @_root_.Risch.Analytic.A6d2.trig_hypB_formBX_base
example : type_of% @trig_hypB_formBX_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hypB_formBX_base := rfl
#same_binders trig_hypB_formBX_base _root_.Risch.Analytic.A6d2.trig_hypB_formBX_base

-- trig_hypK_formBX_base
open Risch.Analytic.A6d2 Risch.Analytic.A6e Risch.Analytic.A6d Risch.Analytic.A5b Risch.Analytic.Alg Risch.Hyp Risch.Hyp.EvenPart Risch.Build Risch.Route Risch.G0 Risch.HypK Risch.G0K Risch.Trig Risch.M2I in
theorem trig_hypK_formBX_base :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (hn : pE.n = 2) (s : HypStored) (o : HypKOffer) (r : HypKResult (QF o.d) (pE.toHyp s))
    (hr : routeExpr3 pr pr2 p.et = .base (.hypK pE hpE hk' hn s o r)) {f : HypKFull (QF o.d) (pE.toHyp s)}
    (hf : r.fullCert = some f) (σ : QF o.d →+* ℂ) (hEven : Even (radDeg (pE.toHyp s).P)) {I : Set ℝ} (hIo : IsOpen I)
    (hIc : IsPreconnected I) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcond : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 →
      ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hP : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0 → lvlFn (pE.toHyp s).P (Real.tan (p.q * x / 2)) ≠ 0)
    (hbr : ∀ x ∈ I, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ W : ℂ → ℂ, HypAlongX p.q (pE.toHyp s).P I W ∧
        FormB I (cvalL L e) (hypKVX σ f p.q W) (hypKTermsX σ f p.q W) :=
  @_root_.Risch.Analytic.A6d2.trig_hypK_formBX_base
example : type_of% @trig_hypK_formBX_base = type_of% @_root_.Risch.Analytic.A6d2.trig_hypK_formBX_base := rfl
#same_binders trig_hypK_formBX_base _root_.Risch.Analytic.A6d2.trig_hypK_formBX_base

-- ADR 0069 stage R2-H (§23.2, signed off §23.7)
-- R2-H's checkers: bodies (ADR 0069 §23.2, signed off §23.7)
open Risch.Analytic.A6r in
example (p : Poly ℚ) (b : ℚ) (up : Bool) : shiftP p b up = CompPoly.CPolynomial.eval₂Hom CompPoly.CPolynomial.CHom
    (CompPoly.CPolynomial.C b + (if up then CompPoly.CPolynomial.X else -CompPoly.CPolynomial.X)) p := rfl
open Risch.Analytic.A6r in
example (l : List (ℚ × Poly ℚ)) : wsos l = (l.map fun x => CompPoly.CPolynomial.C x.1 * (x.2 * x.2)).sum := rfl
open Risch.Analytic.A6r in
example (p : Poly ℚ) (b : ℚ) (up : Bool) (w : PosWH) : checkPosH p b up w =
    (decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&
    decide (shiftP p b up = CompPoly.CPolynomial.X ^ w.m *
      (CompPoly.CPolynomial.C w.w0.c + wsos w.w0.sq + CompPoly.CPolynomial.X * wsos w.w1))) := rfl
open Risch.Analytic.A6r in
example (b : ℚ) (up : Bool) : halfLine b up = if up then Set.Ioi (b : ℝ) else Set.Iio (b : ℝ) := rfl
open Risch.Analytic.A6r in
example (p : Poly ℚ) (b : ℚ) (up : Bool) (w : NzWH) :
    checkNzH p b up w = checkPosH (if w.neg then -p else p) b up w.w := rfl
open Risch.Analytic.A6r Risch.Build in
example (a : Expr) (b : ℚ) (up : Bool) (w : NzWH) : checkCondH (.logArg a) b up w =
    match polyOf a with | some p => !w.neg && checkPosH p b up w.w | none => false := rfl
open Risch.Analytic.A6r Risch.Build in
example (a : Expr) (b : ℚ) (up : Bool) (w : NzWH) : checkCondH (.nonzero a) b up w =
    match polyOf a with | some p => checkNzH p b up w | none => false := rfl
open Risch.Analytic.A6r in
example (cert : RiobooCertQH) : cert.toQ = ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩ := rfl
open Risch.Analytic.A6r Risch.Build in
example (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQH) :
    checkRiobooQH e c cert =
    (decide (c.v = polyIn (Lvl.x n) cert.v.1 / polyIn (Lvl.x n) cert.v.2) &&
    c.logs.length == cert.logs.length &&
    (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn (Lvl.x n) p.2.1 / polyIn (Lvl.x n) p.2.2)) &&
    c.roots.length == cert.rootW.length &&
    (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d (Lvl.x n) p.1 p.2) &&
    (nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).length == cert.nzW.length &&
    ((nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).zip cert.nzW).all (fun p => checkNzH p.1 cert.b cert.up p.2) &&
    e.conditions.length == cert.condW.length &&
    (e.conditions.zip cert.condW).all (fun p => checkCondH p.1 cert.b cert.up p.2)) := rfl

-- evalR_shiftP
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem evalR_shiftP :
    ∀ (p : Poly ℚ) (b : ℚ) (up : Bool) (s : ℝ),
      evalR (shiftP p b up) s = evalR p (b + if up then s else -s) :=
  @_root_.Risch.Analytic.A6r.evalR_shiftP
example : type_of% @evalR_shiftP = type_of% @_root_.Risch.Analytic.A6r.evalR_shiftP := rfl
#same_binders evalR_shiftP _root_.Risch.Analytic.A6r.evalR_shiftP

-- checkPosH_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkPosH_sound :
    ∀ {p : Poly ℚ} {b : ℚ} {up : Bool} {w : PosWH} (h : checkPosH p b up w = true) {t : ℝ}
    (ht : t ∈ halfLine b up),
   0 < evalR p t :=
  @_root_.Risch.Analytic.A6r.checkPosH_sound
example : type_of% @checkPosH_sound = type_of% @_root_.Risch.Analytic.A6r.checkPosH_sound := rfl
#same_binders checkPosH_sound _root_.Risch.Analytic.A6r.checkPosH_sound

-- checkNzH_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkNzH_sound :
    ∀ {p : Poly ℚ} {b : ℚ} {up : Bool} {w : NzWH} (h : checkNzH p b up w = true) {t : ℝ}
    (ht : t ∈ halfLine b up),
   evalR p t ≠ 0 :=
  @_root_.Risch.Analytic.A6r.checkNzH_sound
example : type_of% @checkNzH_sound = type_of% @_root_.Risch.Analytic.A6r.checkNzH_sound := rfl
#same_binders checkNzH_sound _root_.Risch.Analytic.A6r.checkNzH_sound

-- checkCondH_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkCondH_sound :
    ∀ {cd : Expr.Cond} {b : ℚ} {up : Bool} {w : NzWH} (h : checkCondH cd b up w = true) {t : ℝ}
    (ht : t ∈ halfLine b up),
   cd.RealHoldsAt t :=
  @_root_.Risch.Analytic.A6r.checkCondH_sound
example : type_of% @checkCondH_sound = type_of% @_root_.Risch.Analytic.A6r.checkCondH_sound := rfl
#same_binders checkCondH_sound _root_.Risch.Analytic.A6r.checkCondH_sound

-- integrateExpr_halfQ
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem integrateExpr_halfQ :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQH)
    (hk : checkRiobooQH e c cert = true),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      let J := halfLine cert.b cert.up
      (∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
        (∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a) ∧
        ∀ t ∈ J, HasDerivAt H (realValAt t e) t :=
  @_root_.Risch.Analytic.A6r.integrateExpr_halfQ
example : type_of% @integrateExpr_halfQ = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_halfQ := rfl
#same_binders integrateExpr_halfQ _root_.Risch.Analytic.A6r.integrateExpr_halfQ

-- ADR 0069 stage R2-K (§23.3, signed off §23.7)
-- R2-K's checkers: bodies (ADR 0069 §23.3, signed off §23.7)
open Risch.Analytic.A6r in
example (d : ℚ) (u : KE) : kpow d u 0 = ((1, 0), (0, 0)) := rfl
open Risch.Analytic.A6r in
example (d : ℚ) (u : KE) (k : ℕ) : kpow d u (k + 1) = kmul d (kpow d u k) u := rfl
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (u v : ℚ × ℚ) :
    smul d u v =
    (
      (u.1 * v.1 + d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1)) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (u v : KE) :
    kmul d u v =
    (
      (smul d u.1 v.1 - smul d u.2 v.2, smul d u.1 v.2 + smul d u.2 v.1)) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (R : Poly ℚ) (u : KE) :
    kEval d R u =
    (
      ((List.range (R.natDegree + 1)).map fun k => (R.coeff k • (kpow d u k).1, R.coeff k • (kpow d u k).2)).sum) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) :
    nonSq d =
    (
      decide (0 < d) && !decide (Rat.sqrt d * Rat.sqrt d = d)) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (u : ℚ × ℚ) :
    toS d u =
    (
      u.1 + u.2 * Real.sqrt d) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (u : KE) :
    toCK d u =
    (
      (toS d u.1 : ℂ) + (toS d u.2 : ℂ) * Complex.I) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (R : Poly ℚ) (rts : List KE) :
    checkRootsK d R rts =
    (
      nonSq d && decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => kEval d R u == ((0, 0), (0, 0))) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (qs : List (Poly ℚ)) (r : KE) :
    partAK d qs r =
    (
      ((List.range qs.length).map fun k =>
        (CompPoly.CPolynomial.C (kpow d r k).1.1 * qs.getD k 0, CompPoly.CPolynomial.C (kpow d r k).1.2 * qs.getD k 0)).sum) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (qs : List (Poly ℚ)) (r : KE) :
    partBK d qs r =
    (
      ((List.range qs.length).map fun k =>
        (CompPoly.CPolynomial.C (kpow d r k).2.1 * qs.getD k 0, CompPoly.CPolynomial.C (kpow d r k).2.2 * qs.getD k 0)).sum) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example {n : ℕ} (d : ℚ) (θ : Lvl n) (rs : RootSumX n) (w : RootWK) :
    checkRootWK d θ rs w =
    (
      w.qs.length == rs.S.natDegree + 1 &&
        (List.range w.qs.length).all (fun k => decide (rs.S.coeff k = polyIn θ (w.qs.getD k 0))) &&
        checkRootsK d rs.R w.roots && w.chains.length == w.roots.length &&
        (w.roots.zip w.chains).all fun rc => rc.1.2 == (0, 0) ||
          (checkChainQ d (partAK d w.qs rc.1) (partBK d w.qs rc.1) rc.2).isSome) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (d : ℚ) (v : Poly ℚ × Poly ℚ) (logs : List (Poly ℚ × Poly ℚ)) (rootW : List RootWK) :
    nonzeroPolysK d v logs rootW =
    (
      [v.2] ++ logs.flatMap (fun w => [w.1, w.2]) ++
        rootW.flatMap fun w => w.roots.map fun r =>
          if r.2 = (0, 0) then qnorm d (partAK d w.qs r)
          else qnorm d (qmul d (partAK d w.qs r) (partAK d w.qs r) + qmul d (partBK d w.qs r) (partBK d w.qs r))) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (cert : RiobooCertK) :
    RiobooCertK.vq cert =
    (
      ⟨cert.d, cert.gen, cert.v, cert.logs, [], cert.l, cert.u, cert.pts, cert.prec⟩) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (e : Expr) {n : ℕ} (vals : List (ℕ × Lvl n)) {T : Tower n} {f : Lvl n}
    (c : TowerIntegralCert T f) (cert : RiobooCertK) (a b : ℚ) :
    checkRiobooK e vals c cert a b =
    (
      let θ := genElt vals cert.gen
      let s := genExpr e vals cert.gen
      checkGen e vals cert.gen &&
      decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
      decide (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) &&
      checkSubdiv cert.pts cert.l cert.u &&
      (pairs cert.pts).all (fun p =>
        let I := Inclusion.Interval.Icc (Risch.Interval.dDown p.1 cert.prec) (Risch.Interval.dUp p.2 cert.prec)
        (nonzeroPolysK cert.d cert.v cert.logs cert.rootW).all (fun q => noRootOn cert.prec q s p.1 p.2) &&
        e.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec I cd) &&
        s.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec I cd))) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (cert : RiobooCertKL) :
    RiobooCertKL.toK cert =
    (
      ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertKL) :
    checkRiobooKL e c cert =
    (
      let θ := Lvl.x n
      let nz := nonzeroPolysK cert.d cert.v cert.logs cert.rootW
      decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
      nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNz p.1 p.2) &&
      e.conditions.length == cert.condW.length && (e.conditions.zip cert.condW).all (fun p => checkCondL p.1 p.2)) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (cert : RiobooCertKH) :
    RiobooCertKH.toK cert =
    (
      ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertKH) :
    checkRiobooKH e c cert =
    (
      let θ := Lvl.x n
      let nz := nonzeroPolysK cert.d cert.v cert.logs cert.rootW
      decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWK cert.d θ p.1 p.2) &&
      nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNzH p.1 cert.b cert.up p.2) &&
      e.conditions.length == cert.condW.length &&
      (e.conditions.zip cert.condW).all (fun p => checkCondH p.1 cert.b cert.up p.2)) := rfl

-- toCK_injective
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem toCK_injective :
    ∀ {d : ℚ} (h : nonSq d = true),
   Function.Injective (toCK d) :=
  @_root_.Risch.Analytic.A6r.toCK_injective
example : type_of% @toCK_injective = type_of% @_root_.Risch.Analytic.A6r.toCK_injective := rfl
#same_binders toCK_injective _root_.Risch.Analytic.A6r.toCK_injective

-- checkRootsK_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkRootsK_sound :
    ∀ {n : ℕ} (rs : RootSumX n) {d : ℚ} {rts : List KE}
    (h : checkRootsK d rs.R rts = true),
   nonSq d = true ∧ rootsC rs = (rts.map (toCK d)).toFinset :=
  @_root_.Risch.Analytic.A6r.checkRootsK_sound
example : type_of% @checkRootsK_sound = type_of% @_root_.Risch.Analytic.A6r.checkRootsK_sound := rfl
#same_binders checkRootsK_sound _root_.Risch.Analytic.A6r.checkRootsK_sound

-- svalK_ne_zero
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem svalK_ne_zero :
    ∀ {d : ℚ} (hd : 0 ≤ d) {qs : List (Poly ℚ)} {r : KE} {x : ℝ}
    (h : evalR (if r.2 = (0, 0) then qnorm d (partAK d qs r)
      else qnorm d (qmul d (partAK d qs r) (partAK d qs r) + qmul d (partBK d qs r) (partBK d qs r))) x ≠ 0),
      (((toRd d (partAK d qs r)).eval x : ℝ) : ℂ) + (((toRd d (partBK d qs r)).eval x : ℝ) : ℂ) * Complex.I ≠ 0 :=
  @_root_.Risch.Analytic.A6r.svalK_ne_zero
example : type_of% @svalK_ne_zero = type_of% @_root_.Risch.Analytic.A6r.svalK_ne_zero := rfl
#same_binders svalK_ne_zero _root_.Risch.Analytic.A6r.svalK_ne_zero

-- integrateExpr_definiteK
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem integrateExpr_definiteK :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertK) (a b : ℚ)
    (hk : checkRiobooK e o.vals c cert a b = true),
      ∫ x in (a : ℝ)..b, realValAt x e =
        realForm c (vFnQ cert.vq (gFn e o.vals cert.gen)) (uFnQ c cert.vq (gFn e o.vals cert.gen))
            (sFnK c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfK c cert rs α) (gFn e o.vals cert.gen x)) b -
          realForm c (vFnQ cert.vq (gFn e o.vals cert.gen)) (uFnQ c cert.vq (gFn e o.vals cert.gen))
            (sFnK c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfK c cert rs α) (gFn e o.vals cert.gen x)) a :=
  @_root_.Risch.Analytic.A6r.integrateExpr_definiteK
example : type_of% @integrateExpr_definiteK = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_definiteK := rfl
#same_binders integrateExpr_definiteK _root_.Risch.Analytic.A6r.integrateExpr_definiteK

-- integrateExpr_lineK
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem integrateExpr_lineK :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertKL)
    (hk : checkRiobooKL e c cert = true),
      let H := realForm c (vFnQ cert.toK.vq id) (uFnQ c cert.toK.vq id) (sFnK c cert.toK id)
        (fun rs α x => -atanSum (psOfK c cert.toK rs α) x)
      (∀ t : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ (∀ a b : ℝ, ∫ x in a..b, realValAt x e = H b - H a) ∧
        ∀ t : ℝ, HasDerivAt H (realValAt t e) t :=
  @_root_.Risch.Analytic.A6r.integrateExpr_lineK
example : type_of% @integrateExpr_lineK = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_lineK := rfl
#same_binders integrateExpr_lineK _root_.Risch.Analytic.A6r.integrateExpr_lineK

-- integrateExpr_halfK
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem integrateExpr_halfK :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertKH)
    (hk : checkRiobooKH e c cert = true),
      let H := realForm c (vFnQ cert.toK.vq id) (uFnQ c cert.toK.vq id) (sFnK c cert.toK id)
        (fun rs α x => -atanSum (psOfK c cert.toK rs α) x)
      let J := halfLine cert.b cert.up
      (∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
        (∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a) ∧
        ∀ t ∈ J, HasDerivAt H (realValAt t e) t :=
  @_root_.Risch.Analytic.A6r.integrateExpr_halfK
example : type_of% @integrateExpr_halfK = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_halfK := rfl
#same_binders integrateExpr_halfK _root_.Risch.Analytic.A6r.integrateExpr_halfK

-- ADR 0069 §25 (U4: R2-B, T-I, T-X; signed off §25.8)
-- U4's checkers: bodies (ADR 0069 §25, signed off §25.8)
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (p : Poly ℚ) (b1 b2 : ℚ) :
    moebP p b1 b2 =
    (
      ((List.range (p.natDegree + 1)).map fun k => CompPoly.CPolynomial.C (p.coeff k) *
        (CompPoly.CPolynomial.C b1 + CompPoly.CPolynomial.C b2 * CompPoly.CPolynomial.X) ^ k *
        (CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.X) ^ (p.natDegree - k)).sum) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (p : Poly ℚ) (b1 b2 : ℚ) (w : PosWH) :
    checkPosB p b1 b2 w =
    (
      decide (b1 < b2) && checkPosH (moebP p b1 b2) 0 true w) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (p : Poly ℚ) (b1 b2 : ℚ) (w : NzWH) :
    checkNzB p b1 b2 w =
    (
      checkPosB (if w.neg then -p else p) b1 b2 w.w) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (cert : RiobooCertQB) :
    RiobooCertQB.toQ cert =
    (
      ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩) := rfl

open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
example (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQB) :
    checkRiobooQB e c cert =
    (
      let θ := Lvl.x n
      let nz := nonzeroPolysQ cert.d cert.v cert.logs cert.rootW
      decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
      c.logs.length == cert.logs.length &&
      (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
      c.roots.length == cert.rootW.length &&
      (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d θ p.1 p.2) &&
      nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNzB p.1 cert.b1 cert.b2 p.2) &&
      e.conditions.length == cert.condW.length &&
      (e.conditions.zip cert.condW).all (fun p => checkCondB p.1 cert.b1 cert.b2 p.2)) := rfl
open Risch.Analytic.A6r Risch.Build in
example (a : Expr) (b1 b2 : ℚ) (w : NzWH) : checkCondB (.logArg a) b1 b2 w =
    match polyOf a with | some p => !w.neg && checkPosB p b1 b2 w.w | none => false := rfl
open Risch.Analytic.A6r Risch.Build in
example (a : Expr) (b1 b2 : ℚ) (w : NzWH) : checkCondB (.nonzero a) b1 b2 w =
    match polyOf a with | some p => checkNzB p b1 b2 w | none => false := rfl

-- evalR_moebP
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem evalR_moebP :
    ∀ (p : Poly ℚ) (b1 b2 : ℚ) {u : ℝ} (hu : 1 + u ≠ 0),
      evalR (moebP p b1 b2) u = (1 + u) ^ p.natDegree * evalR p ((b1 + b2 * u) / (1 + u)) :=
  @_root_.Risch.Analytic.A6r.evalR_moebP
example : type_of% @evalR_moebP = type_of% @_root_.Risch.Analytic.A6r.evalR_moebP := rfl
#same_binders evalR_moebP _root_.Risch.Analytic.A6r.evalR_moebP

-- checkPosB_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkPosB_sound :
    ∀ {p : Poly ℚ} {b1 b2 : ℚ} {w : PosWH} (h : checkPosB p b1 b2 w = true) {s : ℝ}
    (hs : s ∈ Set.Ioo (b1 : ℝ) b2),
   0 < evalR p s :=
  @_root_.Risch.Analytic.A6r.checkPosB_sound
example : type_of% @checkPosB_sound = type_of% @_root_.Risch.Analytic.A6r.checkPosB_sound := rfl
#same_binders checkPosB_sound _root_.Risch.Analytic.A6r.checkPosB_sound

-- checkNzB_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkNzB_sound :
    ∀ {p : Poly ℚ} {b1 b2 : ℚ} {w : NzWH} (h : checkNzB p b1 b2 w = true) {s : ℝ}
    (hs : s ∈ Set.Ioo (b1 : ℝ) b2),
   evalR p s ≠ 0 :=
  @_root_.Risch.Analytic.A6r.checkNzB_sound
example : type_of% @checkNzB_sound = type_of% @_root_.Risch.Analytic.A6r.checkNzB_sound := rfl
#same_binders checkNzB_sound _root_.Risch.Analytic.A6r.checkNzB_sound

-- checkCondB_sound
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem checkCondB_sound :
    ∀ {cd : Expr.Cond} {b1 b2 : ℚ} {w : NzWH} (h : checkCondB cd b1 b2 w = true) {t : ℝ}
    (ht : t ∈ Set.Ioo (b1 : ℝ) b2),
   cd.RealHoldsAt t :=
  @_root_.Risch.Analytic.A6r.checkCondB_sound
example : type_of% @checkCondB_sound = type_of% @_root_.Risch.Analytic.A6r.checkCondB_sound := rfl
#same_binders checkCondB_sound _root_.Risch.Analytic.A6r.checkCondB_sound

-- integrateExpr_boundedQ
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c in
theorem integrateExpr_boundedQ :
    ∀ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQB)
    (hk : checkRiobooQB e c cert = true),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      let J := Set.Ioo (cert.b1 : ℝ) cert.b2
      (∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
        (∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a) ∧
        ∀ t ∈ J, HasDerivAt H (realValAt t e) t :=
  @_root_.Risch.Analytic.A6r.integrateExpr_boundedQ
example : type_of% @integrateExpr_boundedQ = type_of% @_root_.Risch.Analytic.A6r.integrateExpr_boundedQ := rfl
#same_binders integrateExpr_boundedQ _root_.Risch.Analytic.A6r.integrateExpr_boundedQ
-- trig_cell_lineQ
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_cell_lineQ :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (cert : RiobooCertQL) (hkc : checkRiobooQL p.et c cert = true),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      (∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x) ∧
        ∀ a ∈ I, ∀ b ∈ I, ∫ x in a..b, (cvalL L e x).re =
          H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) :=
  @_root_.Risch.Analytic.A6r.trig_cell_lineQ
example : type_of% @trig_cell_lineQ = type_of% @_root_.Risch.Analytic.A6r.trig_cell_lineQ := rfl
#same_binders trig_cell_lineQ _root_.Risch.Analytic.A6r.trig_cell_lineQ

-- trig_cell_halfQ
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_cell_halfQ :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (cert : RiobooCertQH) (hkc : checkRiobooQH p.et c cert = true)
    (hJt : ∀ x ∈ I, Real.tan (p.q * x / 2) ∈ halfLine cert.b cert.up),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      (∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x) ∧
        ∀ a ∈ I, ∀ b ∈ I, ∫ x in a..b, (cvalL L e x).re =
          H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) :=
  @_root_.Risch.Analytic.A6r.trig_cell_halfQ
example : type_of% @trig_cell_halfQ = type_of% @_root_.Risch.Analytic.A6r.trig_cell_halfQ := rfl
#same_binders trig_cell_halfQ _root_.Risch.Analytic.A6r.trig_cell_halfQ

-- trig_cell_boundedQ
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_cell_boundedQ :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {I : Set ℝ}
    (hIo : IsOpen I) (hIc : I.OrdConnected) (hk : ∀ x ∈ I, KHypsK e x L (D x))
    (hcos : ∀ x ∈ I, Real.cos (p.q * x / 2) ≠ 0)
    (cert : RiobooCertQB) (hkc : checkRiobooQB p.et c cert = true)
    (hJt : ∀ x ∈ I, Real.tan (p.q * x / 2) ∈ Set.Ioo (cert.b1 : ℝ) cert.b2),
      let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
        (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
      (∀ x ∈ I, HasDerivAt (fun x => H (Real.tan (p.q * x / 2))) (cvalL L e x).re x) ∧
        ∀ a ∈ I, ∀ b ∈ I, ∫ x in a..b, (cvalL L e x).re =
          H (Real.tan (p.q * b / 2)) - H (Real.tan (p.q * a / 2)) :=
  @_root_.Risch.Analytic.A6r.trig_cell_boundedQ
example : type_of% @trig_cell_boundedQ = type_of% @_root_.Risch.Analytic.A6r.trig_cell_boundedQ := rfl
#same_binders trig_cell_boundedQ _root_.Risch.Analytic.A6r.trig_cell_boundedQ

-- trig_chart_cross
open Risch.Analytic.A6r Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A5b Risch.Trig Risch.Route Risch.M2I in
theorem trig_chart_cross :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (rc : RepCert) (o : RepOut) (h : repOf p.et rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : routeExpr3 pr pr2 p.et = .base (.base (.direct (.ran rc o h (.integral c hc)))))
    (ho : o.n = 0) (hq : 0 < p.q) (L : ExprK QI → ℂ → ℂ) (D : ∀ s : ℝ, ExpDomain (s : ℂ)) {x₁ x₀ x₂ : ℝ}
    (h₁ : x₁ < x₀) (h₂ : x₀ < x₂) (hx₀ : Real.cos (p.q * x₀ / 2) = 0)
    (hcos : ∀ x ∈ Set.Ioo x₁ x₂, x ≠ x₀ → Real.cos (p.q * x / 2) ≠ 0)
    (hk : ∀ x ∈ Set.Ioo x₁ x₂, KHypsK e x L (D x))
    (cp cm : RiobooCertQH) (hkp : checkRiobooQH p.et c cp = true) (hkm : checkRiobooQH p.et c cm = true)
    (hup : cp.up = true) (hdn : cm.up = false)
    (hJp : ∀ x ∈ Set.Ioo x₁ x₀, Real.tan (p.q * x / 2) ∈ halfLine cp.b cp.up)
    (hJm : ∀ x ∈ Set.Ioo x₀ x₂, Real.tan (p.q * x / 2) ∈ halfLine cm.b cm.up),
      let Hp := realForm c (vFnQ cp.toQ id) (uFnQ c cp.toQ id) (sFnQ c cp.toQ id)
        (fun rs α x => -atanSum (psOfQ c cp.toQ rs α) x)
      let Hm := realForm c (vFnQ cm.toQ id) (uFnQ c cm.toQ id) (sFnQ c cm.toQ id)
        (fun rs α x => -atanSum (psOfQ c cm.toQ rs α) x)
      ∃ Lp Lm, Tendsto Hp atTop (𝓝 Lp) ∧ Tendsto Hm atBot (𝓝 Lm) ∧
        let F := fun x => if x < x₀ then Hp (Real.tan (p.q * x / 2)) - Lp
          else if x = x₀ then 0 else Hm (Real.tan (p.q * x / 2)) - Lm
        (∀ x ∈ Set.Ioo x₁ x₂, HasDerivAt F (cvalL L e x).re x) ∧
          ∀ a ∈ Set.Ioo x₁ x₂, ∀ b ∈ Set.Ioo x₁ x₂, ∫ x in a..b, (cvalL L e x).re = F b - F a :=
  @_root_.Risch.Analytic.A6r.trig_chart_cross
example : type_of% @trig_chart_cross = type_of% @_root_.Risch.Analytic.A6r.trig_chart_cross := rfl
#same_binders trig_chart_cross _root_.Risch.Analytic.A6r.trig_chart_cross
-- ADR 0069 §24 (A6e-2: the G0 route's interval meaning; signed off §25.8)
-- g0_family_exists
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A6d2 Risch.Analytic.A5b Risch.Analytic.Alg Risch.Analytic.A6e Risch.Build Risch.Route Risch.G0 Risch.Trig Risch.M2I Risch.G0F.Route Risch.GCRoute in
theorem g0_family_exists :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))))))
    (J : Set ℝ) (L : ExprK QI → ℂ → ℂ) (D : ∀ x : ℝ, ExpDomain (x : ℂ))
    (hkh : ∀ x ∈ J, KHypsK (toK e) x L (D x)),
      ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L (toK e)) x,
      ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (p.toG0 s).m →+* M (x : ℂ)),
        (∀ a, CohF J fun x hx => φ x hx a) ∧
        ∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L (toK e)) (hF x hx).meromorphicAt = certRHS ic (φ x hx) :=
  @_root_.Risch.Analytic.A6e2.g0_family_exists
example : type_of% @g0_family_exists = type_of% @_root_.Risch.Analytic.A6e2.g0_family_exists := rfl
#same_binders g0_family_exists _root_.Risch.Analytic.A6e2.g0_family_exists

-- g0_cross_of_hyps
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A6d2 Risch.Analytic.A5b Risch.Analytic.Alg Risch.Analytic.A6e Risch.Build Risch.Route Risch.G0 Risch.Trig Risch.M2I Risch.G0F.Route Risch.GCRoute in
theorem g0_cross_of_hyps :
    ∀ (pr : Producers) (pr2 : Producers2) (prF : ProducerF) (prG : ProducerGC) (e : Expr)
    (p : XYProblem) (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr6 pr pr2 prF prG e =
      .base (.base (.base (.base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic))))))))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hkh : ∀ x ∈ J, KHypsK (toK e) x L (D x)),
      ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L (toK e)) x,
      ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (p.toG0 s).m →+* M (x : ℂ)),
        (∀ a, CohF J fun x hx => φ x hx a) ∧
        (∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L (toK e)) (hF x hx).meromorphicAt = certRHS ic (φ x hx)) ∧
        (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ ic) ∧
        ∃ (V : ℝ → ℂ) (U : Lvl (p.toG0 s).m → ℝ → ℂ) (S : RootSumX (p.toG0 s).m → ℂ → ℝ → ℂ)
          (θ : RootSumX (p.toG0 s).m → ℂ → ℝ → ℝ),
          RealRep (J \ exclSet J φ ic) (fun x hx => φ x hx.1 ic.v) V ∧
          (∀ cu ∈ ic.logs, RealRep (J \ exclSet J φ ic) (fun x hx => φ x hx.1 cu.2) (U cu.2)) ∧
          (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ ic)
            (fun x hx => rootArg (x : ℂ) (φ x hx.1) rs α) (S rs α)) ∧
          (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ exclSet J φ ic) (S rs α) (θ rs α)) ∧
          ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L (toK e) t).re t) ∧
            ∀ t ∈ J \ exclSet J φ ic, F t = realForm ic V U S θ t :=
  @_root_.Risch.Analytic.A6e2.g0_cross_of_hyps
example : type_of% @g0_cross_of_hyps = type_of% @_root_.Risch.Analytic.A6e2.g0_cross_of_hyps := rfl
#same_binders g0_cross_of_hyps _root_.Risch.Analytic.A6e2.g0_cross_of_hyps

-- trig_g0_cross
open Risch Risch.Analytic Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Analytic.A6d Risch.Analytic.A6d2 Risch.Analytic.A5b Risch.Analytic.Alg Risch.Analytic.A6e Risch.Build Risch.Route Risch.G0 Risch.Trig Risch.M2I Risch.G0F.Route Risch.GCRoute in
theorem trig_g0_cross :
    ∀ (pr : Producers) (pr2 : Producers2) (e : ExprK QI) (p : TrigProblem)
    (hp : toTrig e = some p) (pE : XYProblem) (hpE : toXY p.et = some pE) (hk' : pE.kind = .g0)
    (s : G0Stored) (c : ParamCert) (hc : checkParam (pE.toG0 s) c = true)
    (hs : checkSrc (pE.toG0 s) c = true) (ic : TowerIntegralCert (pE.toG0 s).T (gOf (pE.toG0 s) c))
    (hic : checkTowerIntegral (pE.toG0 s).T (gOf (pE.toG0 s) c) ic = true)
    (hr : routeExpr3 pr pr2 p.et =
      .base (.base (.g0 pE hpE hk' s (.answer c hc hs (.integral ic hic)))))
    (J : Set ℝ) (hJo : IsOpen J) (hJc : IsPreconnected J) (L : ExprK QI → ℂ → ℂ)
    (D : ∀ x : ℝ, ExpDomain (x : ℂ)) (hkh : ∀ x ∈ J, KHypsK e x L (D x))
    (hcos : ∀ x ∈ J, Real.cos (p.q * x / 2) ≠ 0)
    (hcond : ∀ x ∈ J, ∀ cd ∈ p.et.conditions, cd.RealHoldsAt (Real.tan (p.q * x / 2)))
    (hbr : ∀ x ∈ J, ∀ a, ExprK.log a ∈ e.subterms → (L a x).im = 0),
      ∃ hF : ∀ x ∈ J, AnalyticAt ℂ (cvalL L e) x,
      ∃ φ : ∀ x : ℝ, x ∈ J → (Lvl (pE.toG0 s).m →+* M (x : ℂ)),
        (∀ a, CohF J fun x hx => φ x hx a) ∧
        (∀ x (hx : x ∈ J), mk (x : ℂ) (cvalL L e) (hF x hx).meromorphicAt = certRHS ic (φ x hx)) ∧
        (∀ x ∈ J, ∀ᶠ t in 𝓝[≠] x, t ∉ exclSet J φ ic) ∧
        ∃ (V : ℝ → ℂ) (U : Lvl (pE.toG0 s).m → ℝ → ℂ) (S : RootSumX (pE.toG0 s).m → ℂ → ℝ → ℂ)
          (θ : RootSumX (pE.toG0 s).m → ℂ → ℝ → ℝ),
          RealRep (J \ exclSet J φ ic) (fun x hx => φ x hx.1 ic.v) V ∧
          (∀ cu ∈ ic.logs, RealRep (J \ exclSet J φ ic) (fun x hx => φ x hx.1 cu.2) (U cu.2)) ∧
          (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, RealRep (J \ exclSet J φ ic)
            (fun x hx => rootArg (x : ℂ) (φ x hx.1) rs α) (S rs α)) ∧
          (∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → ContArg (J \ exclSet J φ ic) (S rs α) (θ rs α)) ∧
          ∃ F : ℝ → ℝ, (∀ t ∈ J, HasDerivAt F (cvalL L e t).re t) ∧
            ∀ t ∈ J \ exclSet J φ ic, F t = realForm ic V U S θ t :=
  @_root_.Risch.Analytic.A6e2.trig_g0_cross
example : type_of% @trig_g0_cross = type_of% @_root_.Risch.Analytic.A6e2.trig_g0_cross := rfl
#same_binders trig_g0_cross _root_.Risch.Analytic.A6e2.trig_g0_cross


end Adr69Check
