import Risch.G0F.Exists
import Risch.G0F.Print
import Risch.G0F.Route

/-!
# ADR 0031's signed-off statements, machine-checked against the repository

The statements of ADR 0031 (signed off 2026-11-15 as draft v3, Appendix A) proved so far, each
restated verbatim (docstring and statement) and proved by the repository lemma of the same name,
plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADRs 0020–0028). If a
repository statement drifts from its signed-off text, this file stops compiling. Negative control:
`scripts/test_adr31_statements.py`. Docstrings are not compared. Generated from Appendix A by
`~/scratch/adr31/stmt/gen.py`; each later stage adds the statements it proves, the same way.

Stage F1: S1 (`toL_hom`), S1b (`evalAll_realize`), S2 (`annihilated`). Stage F2: S3
(`checkParamF_irreducible`), S4 (`paramF_pins`). Stage F3: S5 (`runG0F_sound`), S6
(`runG0F_hasElementaryIntegral`), S8 (`holds_reads`), S8b (`holds_forall`), S9 (`runG0F_integral_eq`).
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

/-- **S5 (soundness).** Every answer holds in every realization, for every producer. -/
theorem runG0F_sound (prod : G0FInput → Option G0FCert) (inp : G0FInput)
    (R : G0FRealization inp C L) : (runG0F prod inp).Holds R :=
  by apply _root_.Risch.G0F.runG0F_sound <;> assumption

example : type_of% @runG0F_sound.{u} = type_of% @_root_.Risch.G0F.runG0F_sound.{u} := rfl
#same_binders runG0F_sound _root_.Risch.G0F.runG0F_sound

/-- **S6 (an `integral` answer is elementary).** -/
theorem runG0F_hasElementaryIntegral (prod : G0FInput → Option G0FCert) (inp : G0FInput)
    (R : G0FRealization inp C L) {c : G0FCert} {hc : checkG0F inp c = true}
    {ics : List (Σ fa : Factor, CheckedIC fa)}
    (he : runG0F prod inp = .integral c hc ics) :
    HasElementaryIntegral L R.srcVal :=
  by apply _root_.Risch.G0F.runG0F_hasElementaryIntegral <;> assumption

example : type_of% @runG0F_hasElementaryIntegral.{u} = type_of% @_root_.Risch.G0F.runG0F_hasElementaryIntegral.{u} := rfl
#same_binders runG0F_hasElementaryIntegral _root_.Risch.G0F.runG0F_hasElementaryIntegral

/-- **S8 (v2, review M-1: ADR 0028 X-S9's form; the meaning reads the run's certificate).** If an
answer of the run holds in `R`, then for some answered factor `F(x, E) = 0`, the coordinate map
exists (`∃ ρ, ρ(s) = coord(x, E)`; v3, re-review N-4), and `E` is that factor's **run**
certificate's value along it: a `ρ`-free reading, never another branch's. -/
theorem holds_reads (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics : List (Σ fa : Factor, CheckedIC fa)}
    (he : runG0F prod inp = .integral c hc ics) (R : G0FRealization inp C L)
    (h : (runG0F prod inp).Holds R) :
    ∃ p ∈ ics, p.1.evalAt R.ev R.srcVal = 0 ∧
      (∃ ρ : Lvl 0 →+* L, ρ (Lvl.x 0) = p.1.coordAt R.ev R.srcVal) ∧
      ∀ ρ : Lvl 0 →+* L, ρ (Lvl.x 0) = p.1.coordAt R.ev R.srcVal →
        R.srcVal = certVal C ρ p.2.1 :=
  by apply _root_.Risch.G0F.holds_reads <;> assumption

example : type_of% @holds_reads.{u} = type_of% @_root_.Risch.G0F.holds_reads.{u} := rfl
#same_binders holds_reads _root_.Risch.G0F.holds_reads

/-- **S8b (v2, review M-1: ADR 0028 X-S10's form; the `∀ ρ` half).** For an answer of the run, in
every realization, some answered factor has `F(x, E) = 0`, and **every** `ρ` with the source
equation reads `E` as its certificate's value. -/
theorem holds_forall (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics : List (Σ fa : Factor, CheckedIC fa)}
    (he : runG0F prod inp = .integral c hc ics) (R : G0FRealization inp C L) :
    ∃ p ∈ ics, p.1.evalAt R.ev R.srcVal = 0 ∧
      ∀ ρ : Lvl 0 →+* L, ρ p.1.X = R.ev (Lvl.x 0) → ρ p.1.W = R.srcVal →
        R.srcVal = certVal C ρ p.2.1 :=
  by apply _root_.Risch.G0F.holds_forall <;> assumption

example : type_of% @holds_forall.{u} = type_of% @_root_.Risch.G0F.holds_forall.{u} := rfl
#same_binders holds_forall _root_.Risch.G0F.holds_forall

/-- **S9 (provenance).** The answer's certificates are v1's on the factors' `W·X′`, in order:
`runG0F`'s `integral` carries exactly `ratIntegrals c.factors`. -/
theorem runG0F_integral_eq (prod : G0FInput → Option G0FCert) (inp : G0FInput) {c : G0FCert}
    {hc : checkG0F inp c = true} {ics} (he : runG0F prod inp = .integral c hc ics) :
    prod inp = some c ∧ ratIntegrals c.factors = some ics :=
  by apply _root_.Risch.G0F.runG0F_integral_eq <;> assumption

example : type_of% @runG0F_integral_eq = type_of% @_root_.Risch.G0F.runG0F_integral_eq := rfl
#same_binders runG0F_integral_eq _root_.Risch.G0F.runG0F_integral_eq

/-- **S7 (totality).** A passing certificate is never refused: v1's `risch` answers `integral` on
every `W·X′` (rational integration on `Tower.base`). -/
theorem runG0F_total (prod : G0FInput → Option G0FCert) (inp : G0FInput) (c : G0FCert)
    (hp : prod inp = some c) (hc : checkG0F inp c = true) :
    ∃ ics, runG0F prod inp = .integral c hc ics :=
  by apply _root_.Risch.G0F.runG0F_total <;> assumption

example : type_of% @runG0F_total = type_of% @_root_.Risch.G0F.runG0F_total := rfl
#same_binders runG0F_total _root_.Risch.G0F.runG0F_total

/-- **S10 (v2, review H-1: non-vacuity).** For every input that `checkG0F` accepts (with some
certificate) and every algebraically closed `C` of characteristic 0, a realization exists. (The
nodes adjoined one at a time as algebraic elements over `C(x)`, `r = 0` for a zero base; the
derivation extends uniquely; the constants stay `C`.) -/
theorem exists_g0fRealization {inp : G0FInput} {c : G0FCert} (hc : checkG0F inp c = true)
    (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    ∃ (L : Type u) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (G0FRealization inp C L) :=
  by apply _root_.Risch.G0F.exists_g0fRealization <;> assumption

example : type_of% @exists_g0fRealization.{u} = type_of% @_root_.Risch.G0F.exists_g0fRealization.{u} := rfl
#same_binders exists_g0fRealization _root_.Risch.G0F.exists_g0fRealization


end Risch.G0F.Adr31Statements
