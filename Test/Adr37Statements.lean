import Risch.Analytic.Real

/-!
# ADR 0037's signed-off statements (stage A2), machine-checked against the repository

The statements of ADR 0037 stage A2 (signed off by the lead 2026-11-17, draft v1's Appendix A as
amended by the review's resolutions): A2-H (`integrateC_hasDerivAt`), D-R′
(`hasDerivAt_of_formal`) and D-G's `constants`. Each copy is the signed-off text, proved by the
repository lemma of the same name, plus `type_of% copy = type_of% repo := rfl` and
`#same_binders copy repo` (as ADR 0026's check). If a repository statement drifts from its
signed-off text, this file stops compiling. Negative control: `scripts/test_adr37_statements.py`.
Docstrings are not compared. NV3 is a test (`Test/Adr37Path.lean`), not a library statement.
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

end Adr37Check
