import Risch

/-!
# ADR 0028's signed-off statements, machine-checked against the repository

The statements of ADR 0028 (signed off 2026-11-14 as draft v3, Appendix A) proved so far, each
restated verbatim (docstring and statement) and proved by the repository lemma of the same name,
plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADRs 0020, 0022,
0023 and 0024). If a repository statement drifts from its signed-off text, this file stops
compiling. Negative control: `scripts/test_adr28_statements.py`. Docstrings are not compared.
Generated from Appendix A by `~/scratch/adr28/stmt/gen.py`; each later stage adds the statements
it proves, the same way.

Stage X1: X-S2 (`runG0X_integral_eq`, `runG0X_notElementary_eq`), X-S3 (`chain_integral`), the
helper `rho_ident`, X-S9 (`integral_holds_reads`), X-S10 (`integral_holds_forall`).
-/

universe u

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

namespace Risch.NLM.Adr28Statements

open Risch Risch.NLM Risch.Build Risch.Route Risch.Exp CompPoly
open scoped Differential

section G0X

/-- `ℚ(x)` with `d/dx` (local, as in `Risch.NLM.Defs`). -/
local instance : Differential (Lvl 0) := ⟨Tower.base.D⟩

section Statements

open Polynomial

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **X-S2. Provenance** (rule 9c): the answer is the chain's on the computed problem.
**Proved** (draft v2). -/
theorem runG0X_integral_eq {e : Expr} {P : G0XProblem} {h : toG0X e = some P} {v : Lvl 1}
    {c₀ : ℚ} {w : Lvl 0} (hr : runG0X e = .integral P h v c₀ w) :
    chain (alphaOf P) (betaOf P) P.n P.F = .integral v c₀ w :=
  by apply _root_.Risch.NLM.runG0X_integral_eq <;> assumption

example : type_of% @runG0X_integral_eq = type_of% @_root_.Risch.NLM.runG0X_integral_eq := rfl
#same_binders runG0X_integral_eq _root_.Risch.NLM.runG0X_integral_eq

theorem runG0X_notElementary_eq {e : Expr} {P : G0XProblem} {h : toG0X e = some P}
    {j : ℕ} {m : ℤ} (hr : runG0X e = .notElementary P h j m) :
    chain (alphaOf P) (betaOf P) P.n P.F = .notElementary j m :=
  by apply _root_.Risch.NLM.runG0X_notElementary_eq <;> assumption

example : type_of% @runG0X_notElementary_eq = type_of% @_root_.Risch.NLM.runG0X_notElementary_eq := rfl
#same_binders runG0X_notElementary_eq _root_.Risch.NLM.runG0X_notElementary_eq

/-- **X-S3. The chain's `integral` is its identity** (exact equality in `Lvl 1`). **Proved**
(draft v2; review L-1's calibration). -/
theorem chain_integral {α β : Lvl 0} {n : ℕ} {F v : Lvl 1} {c₀ : ℚ} {w : Lvl 0}
    (h : chain α β n F = .integral v c₀ w) :
    Dη α β n v + (c₀ : Lvl 1) * (Dη α β n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = F :=
  by apply _root_.Risch.NLM.chain_integral <;> assumption

example : type_of% @chain_integral = type_of% @_root_.Risch.NLM.chain_integral := rfl
#same_binders chain_integral _root_.Risch.NLM.chain_integral

/-- `ρ` of the certificate's identity, for any `ρ` respecting `Dη` (helper; proved). -/
theorem rho_ident (P : G0XProblem) (ρ : Lvl 1 →+* L)
    (hD : ∀ g, ρ (Dη (alphaOf P) (betaOf P) P.n g) = (ρ g)′) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0) :
    (ρ v)′ + (c₀ : L) * Differential.logDeriv (ρ (Lvl.t 0)) + ρ (Lvl.up w) =
      ρ (Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
        (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w) :=
  _root_.Risch.NLM.rho_ident P ρ hD v c₀ w

example : type_of% @rho_ident.{u} = type_of% @_root_.Risch.NLM.rho_ident.{u} := rfl
#same_binders rho_ident _root_.Risch.NLM.rho_ident

/-- **X-S9. The `integral` meaning reads the certificate** (v2, review H-1; the review's R1).
For every `n`: if X9 holds, the certificate's identity is exactly `F` in `ℚ(x)(t)`. So the branch
forgery of R-exp-1244 (`−2x·√u`, whose identity is not `F`) fails X9 (Appendix D, F1′).
**Proved.** -/
theorem integral_holds_reads {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem)
    (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
    (H : (G0XResult.integral P h v c₀ w).Holds S X) :
    Dη (alphaOf P) (betaOf P) P.n v + (c₀ : Lvl 1) *
      (Dη (alphaOf P) (betaOf P) P.n (Lvl.t 0) / Lvl.t 0) + Lvl.up w = P.F :=
  _root_.Risch.NLM.integral_holds_reads S X P h v c₀ w H

example : type_of% @integral_holds_reads.{u} = type_of% @_root_.Risch.NLM.integral_holds_reads.{u} := rfl
#same_binders integral_holds_reads _root_.Risch.NLM.integral_holds_reads

/-- **X-S10. The `∀ ρ` form** (the review's R3): if X9 holds, the identity holds in **every**
realization that respects `Dη` and reads `e` as `F`. **Proved.** -/
theorem integral_holds_forall {e : Expr} (S : ExpLog L) (X : L) (P : G0XProblem)
    (h : toG0X e = some P) (v : Lvl 1) (c₀ : ℚ) (w : Lvl 0)
    (H : (G0XResult.integral P h v c₀ w).Holds S X)
    (ρ' : Lvl 1 →+* L) (hD' : ∀ g, ρ' (Dη (alphaOf P) (betaOf P) P.n g) = (ρ' g)′)
    (hF' : e.eval S X = ρ' P.F) :
    e.eval S X = (ρ' v)′ + (c₀ : L) * Differential.logDeriv (ρ' (Lvl.t 0)) + ρ' (Lvl.up w) :=
  _root_.Risch.NLM.integral_holds_forall S X P h v c₀ w H ρ' hD' hF'

example : type_of% @integral_holds_forall.{u} = type_of% @_root_.Risch.NLM.integral_holds_forall.{u} := rfl
#same_binders integral_holds_forall _root_.Risch.NLM.integral_holds_forall


end Statements

end G0X

end Risch.NLM.Adr28Statements

