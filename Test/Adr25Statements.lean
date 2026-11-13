import Risch

/-!
# ADR 0025's signed-off statements, machine-checked against the repository

The statements of ADR 0025 (accepted 2026-11-13, Appendix A) proved so far: S2
(`irreducible_of_checkIrrQ`) and S1 (`irreducible_of_checkIrr`), stage G1a. Each copy is the
signed-off text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0023's check). If a
repository statement drifts from its signed-off text, this file stops compiling. The file grows
with each stage (G1b: S3–S5; G2: S6–S9). Negative control: `scripts/test_adr25_statements.py`.
Docstrings are not compared.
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


namespace Adr25Check

open Risch.GC CompPoly

-- irreducible_of_checkIrrQ (S2): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem irreducible_of_checkIrrQ (g : PQ) (c : IrrCert) (h : checkIrrQ g c = true) :
    Irreducible (CPolynomial.toPoly g) := by
  exact _root_.Risch.GC.irreducible_of_checkIrrQ g c h

example : type_of% @irreducible_of_checkIrrQ = type_of% @_root_.Risch.GC.irreducible_of_checkIrrQ := rfl
#same_binders irreducible_of_checkIrrQ _root_.Risch.GC.irreducible_of_checkIrrQ

-- irreducible_of_checkIrr (S1): text of ADR 0025 Appendix A (accepted 2026-11-13)
theorem irreducible_of_checkIrr (C : Curve) (a : ℚ) (c : IrrCert) (h : checkIrr C a c = true) :
    Irreducible C.toPolyK := by
  exact _root_.Risch.GC.irreducible_of_checkIrr C a c h

example : type_of% @irreducible_of_checkIrr = type_of% @_root_.Risch.GC.irreducible_of_checkIrr := rfl
#same_binders irreducible_of_checkIrr _root_.Risch.GC.irreducible_of_checkIrr

end Adr25Check
