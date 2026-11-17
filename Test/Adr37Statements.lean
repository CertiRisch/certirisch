import Risch.Analytic.Real
import Risch.Analytic.Gaussian

/-!
# ADR 0037's signed-off statements (stage A2), machine-checked against the repository

The statements of ADR 0037 stage A2 (signed off by the lead 2026-11-17, draft v1's Appendix A as
amended by the review's resolutions): A2-H (`integrateC_hasDerivAt`), D-R′
(`hasDerivAt_of_formal`) and D-G's `constants`. Each copy is the signed-off text, proved by the
repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADR 0026's check). If a repository statement drifts from its
signed-off text, this file stops compiling. Negative control: `scripts/test_adr37_statements.py`.
Docstrings are not compared. NV3 is a test (`Test/Adr37Path.lean`), not a library statement.

Stage A1 (signed off by the lead 2026-11-17, Appendix C as amended by the re-review): T3, T4, T6,
T7′, T7, C1, NV2 and NV1 (hypothesis form), with the same comparisons; and **body pins** for the
signed-off definitions D-A1 to D-A3 (`ElemOver`, `ratZ`, `IsElementaryGerm`; re-review L-4), each
`Iff.rfl` or `rfl` against the signed-off body, so a changed body fails to compile even when its
type is unchanged.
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

namespace Adr37Check

open Risch Risch.Build Risch.Interval Risch.Const Risch.Analytic
open scoped Differential

-- constants (D-G): text of ADR 0037 Appendix A (signed off 2026-11-17)
theorem constants {𝕜 : Type} [RCLike 𝕜] (z₀ : 𝕜) (a : M z₀) (ha : a′ = 0) :
    a ∈ Set.range (algebraMap 𝕜 (M z₀)) := by
  apply _root_.Risch.Analytic.constants <;> assumption

example : type_of% @constants = type_of% @_root_.Risch.Analytic.constants := rfl
#same_binders constants _root_.Risch.Analytic.constants

-- hasDerivAt_of_formal (D-R′): text of ADR 0037 Appendix A (signed off 2026-11-17)
theorem hasDerivAt_of_formal (r : ℝ) (e G : Expr)
    (hK : ∀ (L : Type) [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L), X′ = 1 →
      e.Defined S X → G.Defined S X → e.eval S X = (G.eval S X)′)
    (hr : ∀ c ∈ e.conditions ++ G.conditions, c.RealHoldsAt r) :
    HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by
  apply _root_.Risch.Analytic.hasDerivAt_of_formal <;> assumption

example : type_of% @hasDerivAt_of_formal = type_of% @_root_.Risch.Analytic.hasDerivAt_of_formal :=
  rfl
#same_binders hasDerivAt_of_formal _root_.Risch.Analytic.hasDerivAt_of_formal

-- integrateC_hasDerivAt (A2-H): text of ADR 0037 Appendix A (signed off 2026-11-17)
theorem integrateC_hasDerivAt (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    ∀ r : ℝ, |r - x₀| ≤ 1 / 2 ^ p →
      HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by
  apply _root_.Risch.Analytic.integrateC_hasDerivAt <;> assumption

example : type_of% @integrateC_hasDerivAt = type_of% @_root_.Risch.Analytic.integrateC_hasDerivAt :=
  rfl
#same_binders integrateC_hasDerivAt _root_.Risch.Analytic.integrateC_hasDerivAt

-- ElemOver (D-A1): body pin, ADR 0037 Appendix C (signed off 2026-11-17; re-review L-4)
example (z₀ : ℂ) (K : IntermediateField ℂ (M z₀)) (g : M z₀) :
    ElemOver z₀ K g ↔ ∃ (n : ℕ) (t : Fin n → M z₀),
      (∀ i, IsElementaryOver (IntermediateField.adjoin K (t '' Set.Iio i)) (t i)) ∧
      g ∈ IntermediateField.adjoin K (Set.range t) := Iff.rfl

-- ratZ (D-A2): body pin
example (z₀ : ℂ) : ratZ z₀ = IntermediateField.adjoin ℂ {X z₀} := rfl

-- IsElementaryGerm (D-A3): body pin
example (z₀ : ℂ) (g : M z₀) : IsElementaryGerm z₀ g ↔ ElemOver z₀ (ratZ z₀) g := Iff.rfl

-- hasElemAny_of_elemOver (T3): text of ADR 0037 Appendix C (signed off 2026-11-17)
theorem hasElemAny_of_elemOver {z₀ : ℂ} (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K)
    (a : K) (h : ∃ g : M z₀, ElemOver z₀ K g ∧ g′ = (a : M z₀)) :
    letI := restrictDifferential K hK
    HasElementaryIntegralAnyConstants K a :=
  _root_.Risch.Analytic.hasElemAny_of_elemOver K hK a h

example : type_of% @hasElemAny_of_elemOver =
    type_of% @_root_.Risch.Analytic.hasElemAny_of_elemOver := rfl
#same_binders hasElemAny_of_elemOver _root_.Risch.Analytic.hasElemAny_of_elemOver

-- not_elemOver_of_formal (T4)
theorem not_elemOver_of_formal {z₀ : ℂ} (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K)
    (a : K) (h : letI := restrictDifferential K hK
      ¬ HasElementaryIntegralAnyConstants K a) :
    ¬ ∃ g : M z₀, ElemOver z₀ K g ∧ g′ = (a : M z₀) :=
  _root_.Risch.Analytic.not_elemOver_of_formal K hK a h

example : type_of% @not_elemOver_of_formal =
    type_of% @_root_.Risch.Analytic.not_elemOver_of_formal := rfl
#same_binders not_elemOver_of_formal _root_.Risch.Analytic.not_elemOver_of_formal

-- ratZ_le_of_deriv_one (T6)
theorem ratZ_le_of_deriv_one {z₀ : ℂ} (K : IntermediateField ℂ (M z₀)) {y : M z₀} (hy : y ∈ K)
    (hy' : y′ = 1) : ratZ z₀ ≤ K :=
  _root_.Risch.Analytic.ratZ_le_of_deriv_one K hy hy'

example : type_of% @ratZ_le_of_deriv_one =
    type_of% @_root_.Risch.Analytic.ratZ_le_of_deriv_one := rfl
#same_binders ratZ_le_of_deriv_one _root_.Risch.Analytic.ratZ_le_of_deriv_one

-- risch_notElementary_germ_of_realization (T7′)
theorem risch_notElementary_germ_of_realization {z₀ : ℂ} {n : ℕ} (T : Tower n) (f : Lvl n)
    (hr : risch T f = .notElementary) (K : IntermediateField ℂ (M z₀)) (hK : ∀ x ∈ K, x′ ∈ K) :
    letI := restrictDifferential K hK
    ∀ ρ : Realization T ℂ K,
      ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = ((ρ.ρ f : K) : M z₀) :=
  _root_.Risch.Analytic.risch_notElementary_germ_of_realization T f hr K hK

example : type_of% @risch_notElementary_germ_of_realization =
    type_of% @_root_.Risch.Analytic.risch_notElementary_germ_of_realization := rfl
#same_binders risch_notElementary_germ_of_realization
  _root_.Risch.Analytic.risch_notElementary_germ_of_realization

-- risch_notElementary_germ (T7, the A1 headline)
theorem risch_notElementary_germ {z₀ : ℂ} {n : ℕ} (T : Tower n) (f : Lvl n)
    (hr : risch T f = .notElementary) (ρ : Lvl n →+* M z₀) (hρ : ∀ a, ρ (T.D a) = (ρ a)′) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = ρ f :=
  _root_.Risch.Analytic.risch_notElementary_germ T f hr ρ hρ

example : type_of% @risch_notElementary_germ =
    type_of% @_root_.Risch.Analytic.risch_notElementary_germ := rfl
#same_binders risch_notElementary_germ _root_.Risch.Analytic.risch_notElementary_germ

-- exists_primitive_germ (C1)
theorem exists_primitive_germ (z₀ : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f z₀) :
    ∃ g : M z₀, g′ = mk z₀ f hf.meromorphicAt :=
  _root_.Risch.Analytic.exists_primitive_germ z₀ hf

example : type_of% @exists_primitive_germ =
    type_of% @_root_.Risch.Analytic.exists_primitive_germ := rfl
#same_binders exists_primitive_germ _root_.Risch.Analytic.exists_primitive_germ

-- gaussian_germ_realization (NV2)
theorem gaussian_germ_realization (z₀ : ℂ) :
    ∃ ρ : Lvl 1 →+* M z₀, (∀ a, ρ (Tg37.D a) = (ρ a)′) ∧ ρ (Lvl.t 0) = gaussG z₀ :=
  _root_.Risch.Analytic.gaussian_germ_realization z₀

example : type_of% @gaussian_germ_realization =
    type_of% @_root_.Risch.Analytic.gaussian_germ_realization := rfl
#same_binders gaussian_germ_realization _root_.Risch.Analytic.gaussian_germ_realization

-- gaussian_germ_not_elementary (NV1, hypothesis form)
theorem gaussian_germ_not_elementary (z₀ : ℂ) (hg : risch Tg37 (Lvl.t 0) = .notElementary) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = gaussG z₀ :=
  _root_.Risch.Analytic.gaussian_germ_not_elementary z₀ hg

example : type_of% @gaussian_germ_not_elementary =
    type_of% @_root_.Risch.Analytic.gaussian_germ_not_elementary := rfl
#same_binders gaussian_germ_not_elementary _root_.Risch.Analytic.gaussian_germ_not_elementary

-- the signed-off bodies of Tg37 and gaussG (NV1's and NV2's statements mention them)
example : Tg37 = Tower.base.snoc (.exp (-(Lvl.x 0) ^ 2)) := rfl
example (z₀ : ℂ) : gaussG z₀ = mk z₀ (fun z => Complex.exp (-z ^ 2))
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-z ^ 2)) z₀).meromorphicAt := rfl

end Adr37Check
