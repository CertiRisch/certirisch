import Risch.Analytic.Algebraic

/-!
# ADR 0046's signed-off statements (stage A7), machine-checked against the repository

The statements of ADR 0046 (signed off by the lead 2026-11-20 as draft v1, with the review's Lows
folded in at A7-b: G0 restated in the embedding form, D-NZ widened), generated from
`Risch/Analytic/Algebraic.lean` by `~/scratch/a7/stmt/gen_stmts.py` and committed as text. Each copy
is the signed-off statement, proved by the repository lemma of the same name
(`apply … <;> assumption`), plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo`, in sections that repeat the library's `variable`, `include` and `omit`
lines, so the leading binders are the same. **Body pins** for every definition A7 signs off
(`nzB`, `nzK`, `PairBranches`, `antiHyp`, `antiHypB`, `antiHypK`, `G0GermReads`, `embOf`,
`HypGermReads`, `HypBGermReads`, `HypKGermReads`; `KHyps` by its four fields both ways), each
`rfl` or `Iff.rfl`, so a changed body fails to compile even when its type is unchanged. Negative
controls, and the check that the path tests' signed-off statements are in `Test/Adr46Path.lean`
and `Test/Kernel/Adr46{Hyp,HypB,HypK}.lean`: `scripts/test_adr46_statements.py`. Docstrings are
not compared.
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

noncomputable section

namespace Adr46Check
open Risch.Analytic.Alg
open Risch Risch.Analytic Risch.Build Risch.G0 Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology
section Embed
variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (hι : ∀ a : K, ι a′ = (ι a)′)
include hι
-- map_logDeriv
theorem map_logDeriv (a : K) : ι (Differential.logDeriv a) = Differential.logDeriv (ι a) := by
  apply _root_.Risch.Analytic.Alg.map_logDeriv <;> assumption
example : type_of% @map_logDeriv = type_of% @_root_.Risch.Analytic.Alg.map_logDeriv := rfl
#same_binders map_logDeriv _root_.Risch.Analytic.Alg.map_logDeriv

-- certVal_map
theorem certVal_map {n : ℕ} {T : Tower n} {g : Lvl n} (ψ : Lvl n →+* K)
    (ic : TowerIntegralCert T g) :
    ι (certVal ℂ ψ ic) = certVal ℂ (ι.toRingHom.comp ψ) ic := by
  apply _root_.Risch.Analytic.Alg.certVal_map <;> assumption
example : type_of% @certVal_map = type_of% @_root_.Risch.Analytic.Alg.certVal_map := rfl
#same_binders certVal_map _root_.Risch.Analytic.Alg.certVal_map

end Embed
-- certVal_eq_antiGerm_deriv
theorem certVal_eq_antiGerm_deriv (z₀ : ℂ) {n : ℕ} {T : Tower n} {g : Lvl n}
    (φ : Lvl n →+* M z₀) (ic : TowerIntegralCert T g) (ℓ : Lvl n → M z₀)
    (ρ : RootSumX n → ℂ → M z₀) (hℓ : LogBranches z₀ φ ic ℓ) (hρ : RootBranches z₀ φ ic ρ) :
    certVal ℂ φ ic = (antiGerm z₀ φ ic ℓ ρ)′ := by
  apply _root_.Risch.Analytic.Alg.certVal_eq_antiGerm_deriv <;> assumption
example : type_of% @certVal_eq_antiGerm_deriv = type_of% @_root_.Risch.Analytic.Alg.certVal_eq_antiGerm_deriv := rfl
#same_binders certVal_eq_antiGerm_deriv _root_.Risch.Analytic.Alg.certVal_eq_antiGerm_deriv

-- g0_germ_struct
theorem g0_germ_struct (inp : G0Input) (c : ParamCert) (hc : checkParam inp c = true)
    (hs : checkSrc inp c = true) (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) {z₀ : ℂ}
    {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
    (hι : ∀ a : K, ι a′ = (ι a)′) (R : OrigRealization inp ℂ K)
    (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ) :
    (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = ι (R.srcVal inp.src.f) := by
  apply _root_.Risch.Analytic.Alg.g0_germ_struct <;> assumption
example : type_of% @g0_germ_struct = type_of% @_root_.Risch.Analytic.Alg.g0_germ_struct := rfl
#same_binders g0_germ_struct _root_.Risch.Analytic.Alg.g0_germ_struct

-- kbridge_eval
theorem kbridge_eval (e : Expr) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (hL : ∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0)
    (hexp : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (hlogA : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :
    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
      e.eval D.toExpLog (X z₀) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := by
  apply _root_.Risch.Analytic.Alg.kbridge_eval <;> assumption
example : type_of% @kbridge_eval = type_of% @_root_.Risch.Analytic.Alg.kbridge_eval := rfl
#same_binders kbridge_eval _root_.Risch.Analytic.Alg.kbridge_eval

-- valField_germ
theorem valField_germ (e : Expr) (z₀ : ℂ) (S : ExpLog (M z₀)) (hdef : e.Defined S (X z₀)) :
    ∃ hF : ∀ z ∈ valField ℂ S (X z₀) e, z′ ∈ valField ℂ S (X z₀) e,
      letI := restrictDifferential (valField ℂ S (X z₀) e) hF
      let F := valField ℂ S (X z₀) e
      let SF := restrictExpLog S F hF
      let XF : F := ⟨X z₀, mem_valField_X S (X z₀) e⟩
      (∀ c : ℂ, (algebraMap ℂ F c)′ = 0) ∧ (∀ y : F, y′ = 0 → y ∈ (algebraMap ℂ F).range) ∧
      XF′ = 1 ∧ IntermediateField.adjoin ℂ (insert XF {y | ∃ s ∈ e.subterms, y = s.eval SF XF}) = ⊤ ∧
      e.Defined SF XF ∧ ((e.eval SF XF : F) : M z₀) = e.eval S (X z₀) := by
  apply _root_.Risch.Analytic.Alg.valField_germ <;> assumption
example : type_of% @valField_germ = type_of% @_root_.Risch.Analytic.Alg.valField_germ := rfl
#same_binders valField_germ _root_.Risch.Analytic.Alg.valField_germ

-- KHyps (body pin: the four fields, both ways)
example (e : Expr) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (h : KHyps e z₀ L D) :
    (∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z) ∧
    (∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0) ∧
    (∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A) ∧
    (∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) :=
  ⟨h.hL, h.hnz, h.hexp, h.hlogA⟩
example (e : Expr) (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀)
    (h1 : ∀ a, ExprK.log a ∈ (toK e).subterms →
      AnalyticAt ℂ (L a) z₀ ∧ ∀ᶠ z in 𝓝 z₀, Complex.exp (L a z) = cvalL L a z)
    (h2 : ∀ a, ExprK.Cond.nonzero a ∈ (toK e).conditions → cvalL L a z₀ ≠ 0)
    (h3 : ∀ a, ExprK.exp a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (cvalL L a) z₀,
      mk z₀ (cvalL L a) h.meromorphicAt ∈ D.A)
    (h4 : ∀ a, ExprK.log a ∈ (toK e).subterms → ∀ h : AnalyticAt ℂ (L a) z₀,
      mk z₀ (L a) h.meromorphicAt ∈ D.A) : KHyps e z₀ L D :=
  ⟨h1, h2, h3, h4⟩

-- G0GermReads (body pin)
example (e : Expr) (inp : G0Input) {g : Lvl inp.m} (ic : TowerIntegralCert inp.T g) (z₀ : ℂ)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    G0GermReads e inp ic z₀ L D ↔
    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : OrigRealization inp ℂ K,
        ι (R.srcVal inp.src.f) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl inp.m → M z₀) (ρ : RootSumX inp.m → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ρ) ic ℓ → RootBranches z₀ (ι.toRingHom.comp R.ρ) ic ρ →
          (antiGerm z₀ (ι.toRingHom.comp R.ρ) ic ℓ ρ)′ = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := Iff.rfl

-- g0_germ
theorem g0_germ (pr : Producers) (e : Expr) (p : XYProblem) (hp : toXY e = some p)
    (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert) (hc : checkParam (p.toG0 s) c = true)
    (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr pr e = .g0 p hp hk s (.answer c hc hs (.integral ic hic)))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hK : KHyps e z₀ L D) :
    G0GermReads e (p.toG0 s) ic z₀ L D := by
  apply _root_.Risch.Analytic.Alg.g0_germ <;> assumption
example : type_of% @g0_germ = type_of% @_root_.Risch.Analytic.Alg.g0_germ := rfl
#same_binders g0_germ _root_.Risch.Analytic.Alg.g0_germ

-- g0_germ3
theorem g0_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk : p.kind = .g0) (s : G0Stored) (c : ParamCert)
    (hc : checkParam (p.toG0 s) c = true) (hs : checkSrc (p.toG0 s) c = true)
    (ic : TowerIntegralCert (p.toG0 s).T (gOf (p.toG0 s) c))
    (hic : checkTowerIntegral (p.toG0 s).T (gOf (p.toG0 s) c) ic = true)
    (hr : routeExpr3 pr pr2 e = .base (.base (.g0 p hp hk s (.answer c hc hs (.integral ic hic)))))
    (z₀ : ℂ) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hK : KHyps e z₀ L D) :
    G0GermReads e (p.toG0 s) ic z₀ L D := by
  apply _root_.Risch.Analytic.Alg.g0_germ3 <;> assumption
example : type_of% @g0_germ3 = type_of% @_root_.Risch.Analytic.Alg.g0_germ3 := rfl
#same_binders g0_germ3 _root_.Risch.Analytic.Alg.g0_germ3

-- g0_branch_ne_zero
theorem g0_branch_ne_zero (inp : G0Input) (c : ParamCert)
    (ic : TowerIntegralCert inp.T (gOf inp c))
    (hic : checkTowerIntegral inp.T (gOf inp c) ic = true) (z₀ : ℂ) (φ : Lvl inp.m →+* M z₀) :
    (∀ cu ∈ ic.logs, φ cu.2 ≠ 0) ∧ ∀ rs ∈ ic.roots, ∀ α ∈ rootsC rs, rootArg z₀ φ rs α ≠ 0 := by
  apply _root_.Risch.Analytic.Alg.g0_branch_ne_zero <;> assumption
example : type_of% @g0_branch_ne_zero = type_of% @_root_.Risch.Analytic.Alg.g0_branch_ne_zero := rfl
#same_binders g0_branch_ne_zero _root_.Risch.Analytic.Alg.g0_branch_ne_zero

end Adr46Check
namespace Adr46Check
open Risch.Analytic.Alg
open Risch Risch.Analytic Risch.Build Risch.G0 Risch.Hyp Risch.HypK Risch.Hyp.EvenPart
open Risch.Route Risch.Trig Risch.M2I
open scoped Differential
open Filter Topology
-- nzB (body pin)
example (logs : List LogTerm) :
    nzB logs =
    logs.filter fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0) := rfl

-- nzK (body pin)
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (logs : List (LogTermK k)) :
    nzK logs =
    logs.filter fun l => decide (l.c ≠ 0) && decide (l.a ≠ 0) && decide (l.b ≠ 0) := rfl

-- logDeriv_neg_eq
theorem logDeriv_neg_eq {F : Type*} [Field F] [Differential F] (u : F) :
    Differential.logDeriv (-u) = Differential.logDeriv u := by
  apply _root_.Risch.Analytic.Alg.logDeriv_neg_eq <;> assumption
-- `Type*` gives the copy and the library lemma universes of their own: compare at common ones.
universe u0 in
example : type_of% @logDeriv_neg_eq.{u0} = type_of% @_root_.Risch.Analytic.Alg.logDeriv_neg_eq.{u0} := rfl
#same_binders logDeriv_neg_eq _root_.Risch.Analytic.Alg.logDeriv_neg_eq

-- sum_map_filter_of_zero
theorem sum_map_filter_of_zero {α β : Type*} [AddCommMonoid β] (l : List α) (p : α → Bool)
    (g : α → β) (h : ∀ x ∈ l, p x = false → g x = 0) :
    (l.map g).sum = ((l.filter p).map g).sum := by
  apply _root_.Risch.Analytic.Alg.sum_map_filter_of_zero <;> assumption
-- `Type*` gives the copy and the library lemma universes of their own: compare at common ones.
universe u0 u1 in
example : type_of% @sum_map_filter_of_zero.{u0, u1} = type_of% @_root_.Risch.Analytic.Alg.sum_map_filter_of_zero.{u0, u1} := rfl
#same_binders sum_map_filter_of_zero _root_.Risch.Analytic.Alg.sum_map_filter_of_zero

section Anti
variable (z₀ : ℂ)
-- PairBranches (body pin)
example {τ : Type} (logs : List τ) (u v : τ → M z₀) (lp lm : τ → M z₀) :
    PairBranches z₀ logs u v lp lm ↔
    ∀ l ∈ logs, lp l ∈ AnG z₀ ∧ expAn z₀ (lp l) = u l ∧ lm l ∈ AnG z₀ ∧ expAn z₀ (lm l) = v l := Iff.rfl

-- antiHyp (body pin)
example {inp : HypInput} (φ : Lvl 0 →+* M z₀) (Y : M z₀) (f : HypFull inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) :
    antiHyp z₀ φ Y f ℓ ρ =
    antiGerm z₀ φ f.base ℓ ρ + φ f.odd * Y := rfl

-- antiHypB (body pin)
example {inp : HypInput} (φ : Lvl 0 →+* M z₀) (Y : M z₀) (f : HypBFull inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀) :
    antiHypB z₀ φ Y f ℓ ρ lp lm =
    antiGerm z₀ φ f.base ℓ ρ + φ f.w * Y + ((nzB f.logs).map fun l => ((l.c : ℚ) : M z₀) * (lp l - lm l)).sum := rfl

-- antiHypK (body pin)
example {k : Type} [Field k] [DecidableEq k] [CharZero k] {inp : HypInput}
    (φ : Lvl 0 →+* M z₀) (φk : LvlK k 0 →+* M z₀) (Y : M z₀) (f : HypKFull k inp)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀) :
    antiHypK z₀ φ φk Y f ℓ ρ lp lm =
    antiGerm z₀ φ f.base ℓ ρ + φk f.w * Y +
    ((nzK f.logs).map fun l => φk (LvlK.const l.c) * (lp l - lm l)).sum := rfl

-- pairSum_deriv
theorem pairSum_deriv {τ : Type} (logs : List τ) (c u v lp lm : τ → M z₀)
    (hc : ∀ l ∈ logs, (c l)′ = 0) (h : PairBranches z₀ logs u v lp lm) :
    ((logs.map fun l => c l * (lp l - lm l)).sum)′ =
      (logs.map fun l => c l * (Differential.logDeriv (u l) - Differential.logDeriv (v l))).sum := by
  apply _root_.Risch.Analytic.Alg.pairSum_deriv <;> assumption
example : type_of% @pairSum_deriv = type_of% @_root_.Risch.Analytic.Alg.pairSum_deriv := rfl
#same_binders pairSum_deriv _root_.Risch.Analytic.Alg.pairSum_deriv

end Anti
section Struct
variable {z₀ : ℂ} {K : Type} [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀)
  (hι : ∀ a : K, ι a′ = (ι a)′)
include hι
-- hyp_germ_struct
theorem hyp_germ_struct (prod : HypInput → Option HypCert) (inp : HypInput) {f : HypFull inp}
    (hf : (rischHyp prod inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ) :
    (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ = ι R.srcVal := by
  apply _root_.Risch.Analytic.Alg.hyp_germ_struct <;> assumption
example : type_of% @hyp_germ_struct = type_of% @_root_.Risch.Analytic.Alg.hyp_germ_struct := rfl
#same_binders hyp_germ_struct _root_.Risch.Analytic.Alg.hyp_germ_struct

-- hypB_germ_struct
theorem hypB_germ_struct (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) {f : HypBFull inp}
    (hf : (rischHypB prodA prodL inp).fullCert = some f) (R : HypRealization inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
      (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm) :
    (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ = ι R.srcVal := by
  apply _root_.Risch.Analytic.Alg.hypB_germ_struct <;> assumption
example : type_of% @hypB_germ_struct = type_of% @_root_.Risch.Analytic.Alg.hypB_germ_struct := rfl
#same_binders hypB_germ_struct _root_.Risch.Analytic.Alg.hypB_germ_struct

-- hypK_germ_struct
theorem hypK_germ_struct {k : Type} [Field k] [DecidableEq k] [CharZero k]
    [Algebra.IsAlgebraic ℚ k] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK k))
    (inp : HypInput) {f : HypKFull k inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) (R : HypRealizationK k inp ℂ K)
    (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀)
    (hℓ : LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ)
    (hρ : RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ)
    (hp : PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
      (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm) :
    (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
      ι R.srcVal := by
  apply _root_.Risch.Analytic.Alg.hypK_germ_struct <;> assumption
example : type_of% @hypK_germ_struct = type_of% @_root_.Risch.Analytic.Alg.hypK_germ_struct := rfl
#same_binders hypK_germ_struct _root_.Risch.Analytic.Alg.hypK_germ_struct

end Struct
section Excluded
variable (z₀ : ℂ)
-- baseInt_ne_zero
theorem baseInt_ne_zero (A : Lvl 0) (φ : Lvl 0 →+* M z₀) :
    (∀ cu ∈ (baseInt A).logs, φ cu.2 ≠ 0) ∧
    ∀ rs ∈ (baseInt A).roots, ∀ α ∈ rootsC rs, rootArg z₀ φ rs α ≠ 0 := by
  apply _root_.Risch.Analytic.Alg.baseInt_ne_zero <;> assumption
example : type_of% @baseInt_ne_zero = type_of% @_root_.Risch.Analytic.Alg.baseInt_ne_zero := rfl
#same_binders baseInt_ne_zero _root_.Risch.Analytic.Alg.baseInt_ne_zero

-- HypResult.fullCert_base
theorem HypResult.fullCert_base {inp : HypInput} (r : HypResult inp) {f : HypFull inp}
    (hf : r.fullCert = some f) : f.base = baseInt inp.A := by
  apply _root_.Risch.Analytic.Alg.HypResult.fullCert_base <;> assumption
example : type_of% @HypResult.fullCert_base = type_of% @_root_.Risch.Analytic.Alg.HypResult.fullCert_base := rfl
#same_binders HypResult.fullCert_base _root_.Risch.Analytic.Alg.HypResult.fullCert_base

-- HypBResult.fullCert_base
theorem HypBResult.fullCert_base {inp : HypInput} (r : HypBResult inp) {f : HypBFull inp}
    (hf : r.fullCert = some f) : f.base = baseInt inp.A := by
  apply _root_.Risch.Analytic.Alg.HypBResult.fullCert_base <;> assumption
example : type_of% @HypBResult.fullCert_base = type_of% @_root_.Risch.Analytic.Alg.HypBResult.fullCert_base := rfl
#same_binders HypBResult.fullCert_base _root_.Risch.Analytic.Alg.HypBResult.fullCert_base

-- HypKResult.fullCert_base
theorem HypKResult.fullCert_base {k : Type} [Field k] [DecidableEq k] [CharZero k]
    {inp : HypInput} (r : HypKResult k inp) {f : HypKFull k inp} (hf : r.fullCert = some f) :
    f.base = baseInt inp.A := by
  apply _root_.Risch.Analytic.Alg.HypKResult.fullCert_base <;> assumption
example : type_of% @HypKResult.fullCert_base = type_of% @_root_.Risch.Analytic.Alg.HypKResult.fullCert_base := rfl
#same_binders HypKResult.fullCert_base _root_.Risch.Analytic.Alg.HypKResult.fullCert_base

variable {K : Type} [Field K] [Differential K] [Algebra ℂ K]
-- hypB_pair_ne_zero
theorem hypB_pair_ne_zero {inp : HypInput} (r : HypBResult inp) {f : HypBFull inp}
    (hf : r.fullCert = some f) (R : HypRealization inp ℂ K) :
    ∀ l ∈ nzB f.logs, R.ev l.a + R.ev l.b * R.y ≠ 0 ∧ R.ev l.a - R.ev l.b * R.y ≠ 0 := by
  apply _root_.Risch.Analytic.Alg.hypB_pair_ne_zero <;> assumption
example : type_of% @hypB_pair_ne_zero = type_of% @_root_.Risch.Analytic.Alg.hypB_pair_ne_zero := rfl
#same_binders hypB_pair_ne_zero _root_.Risch.Analytic.Alg.hypB_pair_ne_zero

-- hypK_pair_ne_zero
theorem hypK_pair_ne_zero {k : Type} [Field k] [DecidableEq k] [CharZero k] {inp : HypInput}
    (r : HypKResult k inp) {f : HypKFull k inp} (hf : r.fullCert = some f)
    (R : HypRealizationK k inp ℂ K) :
    ∀ l ∈ nzK f.logs, R.evK l.a + R.evK l.b * R.y ≠ 0 ∧ R.evK l.a - R.evK l.b * R.y ≠ 0 := by
  apply _root_.Risch.Analytic.Alg.hypK_pair_ne_zero <;> assumption
example : type_of% @hypK_pair_ne_zero = type_of% @_root_.Risch.Analytic.Alg.hypK_pair_ne_zero := rfl
#same_binders hypK_pair_ne_zero _root_.Risch.Analytic.Alg.hypK_pair_ne_zero

omit [Differential K] in
-- emb_ne_zero
theorem emb_ne_zero (ι : K →ₐ[ℂ] M z₀) {a : K} (ha : a ≠ 0) : ι a ≠ 0 := by
  apply _root_.Risch.Analytic.Alg.emb_ne_zero <;> assumption
example : type_of% @emb_ne_zero = type_of% @_root_.Risch.Analytic.Alg.emb_ne_zero := rfl
#same_binders emb_ne_zero _root_.Risch.Analytic.Alg.emb_ne_zero

end Excluded
section Route
variable (z₀ : ℂ)
-- embOf (body pin)
example (F : IntermediateField ℂ (M z₀)) (K' : IntermediateField ℂ F) :
    embOf z₀ F K' =
    F.val.comp K'.val := rfl

-- embOf_deriv
theorem embOf_deriv (F : IntermediateField ℂ (M z₀)) (hF : ∀ z ∈ F, z′ ∈ F)
    (K' : IntermediateField ℂ F) :
    let _ := restrictDifferential F hF
    ∀ hK' : ∀ z ∈ K', z′ ∈ K',
    let _ := restrictDifferential K' hK'
    ∀ a : K', embOf z₀ F K' a′ = (embOf z₀ F K' a)′ := by
  apply _root_.Risch.Analytic.Alg.embOf_deriv <;> assumption
example : type_of% @embOf_deriv = type_of% @_root_.Risch.Analytic.Alg.embOf_deriv := rfl
#same_binders embOf_deriv _root_.Risch.Analytic.Alg.embOf_deriv

-- HypGermReads (body pin)
example (e : Expr) (inp : HypInput) (f : HypFull inp) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) :
    HypGermReads z₀ e inp f L D ↔
    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          (antiHyp z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ)′ =
            mk z₀ (cvalL L (toK e)) hF.meromorphicAt := Iff.rfl

-- HypBGermReads (body pin)
example (e : Expr) (inp : HypInput) (f : HypBFull inp) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) :
    HypBGermReads z₀ e inp f L D ↔
    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : HypRealization inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTerm → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzB f.logs) (fun l => ι (R.ev l.a + R.ev l.b * R.y))
            (fun l => ι (R.ev l.a - R.ev l.b * R.y)) lp lm →
          (antiHypB z₀ (ι.toRingHom.comp R.ev) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L (toK e)) hF.meromorphicAt := Iff.rfl

-- HypKGermReads (body pin)
example {k : Type} [Field k] [DecidableEq k] [CharZero k] (e : Expr) (inp : HypInput)
    (f : HypKFull k inp) (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) :
    HypKGermReads z₀ e inp f L D ↔
    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    (∃ (K : Type) (_ : Field K) (_ : Differential K) (_ : Algebra ℂ K) (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) ∧ ∃ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt) ∧
    ∀ (K : Type) [Field K] [Differential K] [Algebra ℂ K] (ι : K →ₐ[ℂ] M z₀),
      (∀ a : K, ι a′ = (ι a)′) → ∀ R : HypRealizationK k inp ℂ K,
        ι R.srcVal = mk z₀ (cvalL L (toK e)) hF.meromorphicAt →
        ∀ (ℓ : Lvl 0 → M z₀) (ρ : RootSumX 0 → ℂ → M z₀) (lp lm : LogTermK k → M z₀),
          LogBranches z₀ (ι.toRingHom.comp R.ev) f.base ℓ →
          RootBranches z₀ (ι.toRingHom.comp R.ev) f.base ρ →
          PairBranches z₀ (nzK f.logs) (fun l => ι (R.evK l.a + R.evK l.b * R.y))
            (fun l => ι (R.evK l.a - R.evK l.b * R.y)) lp lm →
          (antiHypK z₀ (ι.toRingHom.comp R.ev) (ι.toRingHom.comp R.evK) (ι R.y) f ℓ ρ lp lm)′ =
            mk z₀ (cvalL L (toK e)) hF.meromorphicAt := Iff.rfl

-- route3_model
theorem route3_model (pr : Producers) (pr2 : Producers2) (e : Expr) (L : ExprK QI → ℂ → ℂ)
    (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    e.Defined D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalL L (toK e)) z₀,
    ∃ hFs : ∀ z ∈ valField ℂ D.toExpLog (X z₀) e, z′ ∈ valField ℂ D.toExpLog (X z₀) e,
      let _ := restrictDifferential (valField ℂ D.toExpLog (X z₀) e) hFs
      let F := valField ℂ D.toExpLog (X z₀) e
      let SF := restrictExpLog D.toExpLog F hFs
      let XF : F := ⟨X z₀, mem_valField_X D.toExpLog (X z₀) e⟩
      (routeExpr3 pr pr2 e).Holds ℂ SF XF ∧
      ((e.eval SF XF : F) : M z₀) = mk z₀ (cvalL L (toK e)) hF.meromorphicAt := by
  apply _root_.Risch.Analytic.Alg.route3_model <;> assumption
example : type_of% @route3_model = type_of% @_root_.Risch.Analytic.Alg.route3_model := rfl
#same_binders route3_model _root_.Risch.Analytic.Alg.route3_model

-- hyp_germ3
theorem hyp_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 e = .hyp p hp nq hq s r)
    {f : HypFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (nq.q.toHyp s) f L D := by
  apply _root_.Risch.Analytic.Alg.hyp_germ3 <;> assumption
example : type_of% @hyp_germ3 = type_of% @_root_.Risch.Analytic.Alg.hyp_germ3 := rfl
#same_binders hyp_germ3 _root_.Risch.Analytic.Alg.hyp_germ3

-- hypB_germ3
theorem hypB_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (r : HypBResult (nq.q.toHyp s)) (hr : routeExpr3 pr pr2 e = .hypB p hp nq hq s r)
    {f : HypBFull (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (nq.q.toHyp s) f L D := by
  apply _root_.Risch.Analytic.Alg.hypB_germ3 <;> assumption
example : type_of% @hypB_germ3 = type_of% @_root_.Risch.Analytic.Alg.hypB_germ3 := rfl
#same_binders hypB_germ3 _root_.Risch.Analytic.Alg.hypB_germ3

-- hypK_germ3
theorem hypK_germ3 (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (nq : NormProblem) (hq : normXY p = some nq) (s : HypStored)
    (o : HypKOffer) (r : HypKResult (QF o.d) (nq.q.toHyp s))
    (hr : routeExpr3 pr pr2 e = .hypK p hp nq hq s o r)
    {f : HypKFull (QF o.d) (nq.q.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (nq.q.toHyp s) f L D := by
  apply _root_.Risch.Analytic.Alg.hypK_germ3 <;> assumption
example : type_of% @hypK_germ3 = type_of% @_root_.Risch.Analytic.Alg.hypK_germ3 := rfl
#same_binders hypK_germ3 _root_.Risch.Analytic.Alg.hypK_germ3

-- hyp_germ3_base
theorem hyp_germ3_base (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypResult (p.toHyp s)) (hr : routeExpr3 pr pr2 e = .base (.base (.hyp p hp hk' hn s r)))
    {f : HypFull (p.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypGermReads z₀ e (p.toHyp s) f L D := by
  apply _root_.Risch.Analytic.Alg.hyp_germ3_base <;> assumption
example : type_of% @hyp_germ3_base = type_of% @_root_.Risch.Analytic.Alg.hyp_germ3_base := rfl
#same_binders hyp_germ3_base _root_.Risch.Analytic.Alg.hyp_germ3_base

-- hypB_germ3_base
theorem hypB_germ3_base (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored)
    (r : HypBResult (p.toHyp s)) (hr : routeExpr3 pr pr2 e = .base (.hypB p hp hk' hn s r))
    {f : HypBFull (p.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypBGermReads z₀ e (p.toHyp s) f L D := by
  apply _root_.Risch.Analytic.Alg.hypB_germ3_base <;> assumption
example : type_of% @hypB_germ3_base = type_of% @_root_.Risch.Analytic.Alg.hypB_germ3_base := rfl
#same_binders hypB_germ3_base _root_.Risch.Analytic.Alg.hypB_germ3_base

-- hypK_germ3_base
theorem hypK_germ3_base (pr : Producers) (pr2 : Producers2) (e : Expr) (p : XYProblem)
    (hp : toXY e = some p) (hk' : p.kind = .g0) (hn : p.n = 2) (s : HypStored) (o : HypKOffer)
    (r : HypKResult (QF o.d) (p.toHyp s)) (hr : routeExpr3 pr pr2 e = .base (.hypK p hp hk' hn s o r))
    {f : HypKFull (QF o.d) (p.toHyp s)} (hf : r.fullCert = some f)
    (L : ExprK QI → ℂ → ℂ) (D : ExpDomain z₀) (hk : KHyps e z₀ L D) :
    HypKGermReads z₀ e (p.toHyp s) f L D := by
  apply _root_.Risch.Analytic.Alg.hypK_germ3_base <;> assumption
example : type_of% @hypK_germ3_base = type_of% @_root_.Risch.Analytic.Alg.hypK_germ3_base := rfl
#same_binders hypK_germ3_base _root_.Risch.Analytic.Alg.hypK_germ3_base

end Route
end Adr46Check

