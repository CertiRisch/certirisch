import Risch

/-!
# ADR 0031's signed-off statements, machine-checked against the repository

The statements of ADR 0031 (signed off 2026-11-15 as draft v3, Appendix A) proved so far, each
restated verbatim (docstring and statement) and proved by the repository lemma of the same name,
plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADRs 0020–0028). If a
repository statement drifts from its signed-off text, this file stops compiling. Negative control:
`scripts/test_adr31_statements.py`. Docstrings are not compared. Generated from Appendix A by
`~/scratch/adr31/stmt/gen.py`; each later stage adds the statements it proves, the same way.

Stage F1: S1 (`toL_hom`), S1b (`evalAll_realize`), S2 (`annihilated`). Stage F2: S3
(`checkParamF_irreducible`), S4 (`paramF_pins`).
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

namespace Risch.G0F.Adr31Statements

open Risch Risch.Run Risch.G0 Risch.G0F
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- **S1 (v2, review L-5: the hom lemma).** If the bases read in `L` are the node values' powers
(`toL(baseᵢ) = rᵢ^{qᵢ}` for `i < j`), the evaluation `A → L` at level `j` is a ring hom on
representatives: it respects `add`, `mul`, constants, the generators and `evalPoly`, and sends
every representative that `isZero` accepts to `0`. -/
theorem toL_hom (ev : Lvl 0 →+* L) (r : ℕ → L) (qs : ℕ → ℕ) (bs : List AW) (j : ℕ)
    (hq : ∀ i < j, 1 ≤ qs i)
    (hb : ∀ i < j, AW.toL ev r i (bs.getD i (AW.zero i)) = r i ^ qs i) :
    (∀ a b, AW.toL ev r j (AW.add j a b) = AW.toL ev r j a + AW.toL ev r j b) ∧
    (∀ a b, AW.toL ev r j (AW.mul qs bs j a b) = AW.toL ev r j a * AW.toL ev r j b) ∧
    (∀ c, AW.toL ev r j (AW.const j c) = ev c) ∧
    (∀ i < j, AW.toL ev r j (AW.gen j i) = r i) ∧
    (∀ cs e, AW.toL ev r j (AW.evalPoly qs bs j cs e) =
      (cs.zipIdx.map fun p => ev p.1 * AW.toL ev r j e ^ p.2).sum) ∧
    (∀ a, AW.isZero j a = true → AW.toL ev r j a = 0) :=
  by apply _root_.Risch.G0F.toL_hom <;> assumption

example : type_of% @toL_hom.{u} = type_of% @_root_.Risch.G0F.toL_hom.{u} := rfl
#same_binders toL_hom _root_.Risch.G0F.toL_hom

/-- **S1b (the evaluation reads the realization).** With well-formed nodes and the bases and the
integrand evaluating in `A` (all witnesses used), in every realization the bases read as
`rᵢ^{qᵢ}` and the integrand as `srcVal`. -/
theorem evalAll_realize {inp : G0FInput} {invs : List AW} {bs : List AW} {e : AW}
    (h : (evalAll inp).run invs = some ((bs, e), []))
    (hwf : (List.range inp.nodes.length).all (fun i => decide (2 ≤ qsOf inp.nodes i) &&
      decide ((inp.nodes.getD i default).base.refs ≤ i)) = true)
    (R : G0FRealization inp C L) :
    (∀ i < inp.nodes.length, AW.toL R.ev R.r i (bs.getD i (AW.zero i)) =
      R.r i ^ qsOf inp.nodes i) ∧
    AW.toL R.ev R.r inp.nodes.length e = R.srcVal :=
  by apply _root_.Risch.G0F.evalAll_realize <;> assumption

example : type_of% @evalAll_realize.{u} = type_of% @_root_.Risch.G0F.evalAll_realize.{u} := rfl
#same_binders evalAll_realize _root_.Risch.G0F.evalAll_realize

/-- **S2 (every branch lands on a certified factor).** A passing certificate: in every
realization, the integrand's value is a root of one of the factors. (From S1 and S1b.) -/
theorem annihilated {inp : G0FInput} {c : G0FCert} (hc : checkG0F inp c = true)
    (R : G0FRealization inp C L) : ∃ fa ∈ c.factors, fa.evalAt R.ev R.srcVal = 0 :=
  by apply _root_.Risch.G0F.annihilated <;> assumption

example : type_of% @annihilated.{u} = type_of% @_root_.Risch.G0F.annihilated.{u} := rfl
#same_binders annihilated _root_.Risch.G0F.annihilated

/-- **S3 (a certified factor is irreducible).** `checkParamF` ⇒ `F` irreducible over `ℚ(x)`
(ADR 0009's G1b with `F` for `Yⁿ − a`). S4 needs only this (review L-3). -/
theorem checkParamF_irreducible {fa : Factor} (h : checkParamF fa = true) :
    Irreducible ((fa.F.zipIdx.map fun p => Polynomial.C (toR0 p.1) *
      Polynomial.X ^ p.2).sum : Polynomial (RatFunc ℚ)) :=
  by apply _root_.Risch.G0F.checkParamF_irreducible <;> assumption

example : type_of% @checkParamF_irreducible = type_of% @_root_.Risch.G0F.checkParamF_irreducible := rfl
#same_binders checkParamF_irreducible _root_.Risch.G0F.checkParamF_irreducible

/-- **S4 (the source equation pins `ρ`).** For a certified factor and any root `w` of `F(x, ·)`
in a realization, exactly one ring hom `ρ : ℚ(s) → L` has `ρ(X) = x` and `ρ(W) = w`; it sends
`s ↦ coord(x, w)`. (ADR 0009's `IsParam.realize` and `checkParam_unique`, with `F`.) -/
theorem paramF_pins {inp : G0FInput} {fa : Factor} (h : checkParamF fa = true)
    (R : G0FRealization inp C L) (w : L) (hw : fa.evalAt R.ev w = 0) :
    ∃! ρ : Lvl 0 →+* L, ρ fa.X = R.ev (Lvl.x 0) ∧ ρ fa.W = w :=
  by apply _root_.Risch.G0F.paramF_pins <;> assumption

example : type_of% @paramF_pins.{u} = type_of% @_root_.Risch.G0F.paramF_pins.{u} := rfl
#same_binders paramF_pins _root_.Risch.G0F.paramF_pins


end Risch.G0F.Adr31Statements
