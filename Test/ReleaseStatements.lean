import Risch.AlgC.M4.P8.CompleteM4
import Risch.S2b.RadComplete
import Risch.B1.Headlines
import Risch.Rational.IntegrateSound

/-!
# Four headlines without a verbatim pin until v3.0, machine-checked against the repository

The pre-publication scrub of 2026-12-13 (`notes/pre-release/findings-2026-12-13.md`, F4) found four
headlines that no `Test/*Statements.lean` file restated verbatim. The lead asked for pins (2026-12-13):

* `completeOn_M4`: ADR 0062 §2.17's signed text (T2, `completeOn_M4 : CompleteOn2 S4 integrateM4`);
* `integrateE_completeOn_N1_of_R2`: ADR 0064 §16.24's statement (the signed `integrateE_completeOn_N1`
  plus the hypothesis `hR2`, known debt 43), as merged at `e4a97da`;
* `rischW_invalidTower_iff`: ADR 0006's H2, `rischV_invalidTower_iff`'s text (pinned in
  `Test/Adr6Statements.lean`) with `rischV` read as `rischW` (signed off by the lead, 2026-11-07;
  ADR 0007's fate table);
* `integrateRational_sound`: the Phase 1 headline (ADR 0003, task 9), its statement unchanged since
  2026-10-29 (`b19193f9`); until now `Test/IntegrateSound.lean` only applied it.

Each copy is that text, proved by the repository theorem of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0014's check). If a
repository statement drifts from the pinned text, this file stops compiling. Negative control:
`scripts/test_release_statements.py`. Docstrings are not compared.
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

namespace Risch.Test.ReleaseStatements

section M4

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
  Risch.AlgC.M4.P7 Risch.AlgC.M4.P8

-- completeOn_M4: text of ADR 0062 §2.17, T2 (signed off by the lead)
theorem completeOn_M4 : CompleteOn2 S4 integrateM4 :=
  _root_.Risch.AlgC.M4.P8.completeOn_M4

example : type_of% @completeOn_M4 = type_of% @_root_.Risch.AlgC.M4.P8.completeOn_M4 := rfl
#same_binders completeOn_M4 _root_.Risch.AlgC.M4.P8.completeOn_M4

end M4

section N1

open Risch Risch.S2 Risch.Run Risch.FF Risch.PF Risch.TB Risch.M2I Risch.S2b Risch.S2b.RadDyn
  Risch.Analytic Risch.Roots
open Risch.Build (ExpLog)
open scoped Differential

-- integrateE_completeOn_N1_of_R2: text of ADR 0064 §16.24 (merged at e4a97da; known debt 43)
theorem integrateE_completeOn_N1_of_R2 (rep : FQRep) (hrep : ∀ {n : ℕ} (x : FQ n), FQ.mk (rep x) = x)
    {k : ℕ}
    (hR2 : ∀ e₀ : ExprK (FQ k), S2bInN1 rep e₀ → ∀ c : RepCertC (FQ k) (FQ (k + nEL e₀)),
      buildFQ rep k e₀ = .ok c → c.descent = none →
      ∀ gens ders, RadDyn.gensOf c.ledger (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ c.ledger).1
        (RadDyn.splitLedger (cfFQ rep k (nEL e₀)).σ c.ledger).2 = some (gens, ders) →
        freeE rep ptDyn k (nEL e₀) (c.ledger.filter fun ent => !(RadCert.mk gens ders).dep.contains ent.idx) = true) :
    ExpCompleteOn (fun e₀ => S2bInW₂ rep e₀ ∨ S2bInN1 rep e₀) (runE (towerBuilderFQ k) rep) :=
  _root_.Risch.S2b.integrateE_completeOn_N1_of_R2 rep hrep hR2

example : type_of% @integrateE_completeOn_N1_of_R2 =
    type_of% @_root_.Risch.S2b.integrateE_completeOn_N1_of_R2 := rfl
#same_binders integrateE_completeOn_N1_of_R2 _root_.Risch.S2b.integrateE_completeOn_N1_of_R2

end N1

section H2

open Risch Risch.Exp Risch.Run Risch.P11b Risch.B1

-- rischW_invalidTower_iff: ADR 0006's H2 (`rischV_invalidTower_iff`'s text) with rischV read as rischW
theorem rischW_invalidTower_iff {n : ℕ} (T : Tower n) (f : Lvl n) :
    (∃ w, rischW T f = .invalidTower w) ↔ ¬ IsRegularTower T :=
  _root_.Risch.B1.rischW_invalidTower_iff T f

example : type_of% @rischW_invalidTower_iff = type_of% @_root_.Risch.B1.rischW_invalidTower_iff := rfl
#same_binders rischW_invalidTower_iff _root_.Risch.B1.rischW_invalidTower_iff

end H2

section Rational

open Risch CompPoly CPolynomial
open scoped Differential Risch

-- integrateRational_sound: the Phase 1 headline (ADR 0003, task 9), unchanged since b19193f9
theorem integrateRational_sound (f : RatFn ℚ) :
    match integrateRational f with
    | .integral c =>
        f.toRatFunc = c.v.toRatFunc′ +
            (c.logs.map fun aG => RatFunc.C aG.1 *
              Differential.logDeriv (algebraMap (Polynomial ℚ) (RatFunc ℚ) aG.2.toPoly)).sum ∧
          ∀ aG ∈ c.logs, aG.2 ≠ 0
    | .needsAlgebraicExtension p =>
        0 < p.toPoly.natDegree ∧ (∀ a : ℚ, p.toPoly.eval a ≠ 0) ∧
          p.toPoly ∣ logResultant f.toRatFunc
    | .internalError => True :=
  _root_.Risch.integrateRational_sound f

example : type_of% @integrateRational_sound = type_of% @_root_.Risch.integrateRational_sound := rfl
#same_binders integrateRational_sound _root_.Risch.integrateRational_sound

end Rational

end Risch.Test.ReleaseStatements
