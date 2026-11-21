import Risch.Tor.Half.Run

/-!
# ADR 0020 milestone 2 (route S): the signed-off statements, machine-checked

The statements of ADR 0020's milestone-2 amendment (route S; signed off by the lead on 2026-11-21
as draft v2b, Appendix C): U14 (`halve_realization`), U15 (`checkHalf_not_elementary`), U16–U20
(`rischTorH_sound`, `rischTorH_base`, `rischTorH_refused_iff`, `checkHalf_consistent`,
`exists_realization_torH`). U12 and U13 are cited library theorems (`Risch/ChangeGen.lean`), not
statements of this amendment. Each copy is the signed-off text, proved by the repository lemma of
the same name, plus `type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as
`Test/Adr20Statements.lean`). T8–T12 and the statement helpers are pinned to their signed-off
bodies by `rfl`. If a repository statement or definition drifts from its signed-off text, this file
stops compiling. Negative control: `scripts/test_adr20m2_statements.py`. Docstrings are not
compared.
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

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Risch.Tor
open scoped Differential

namespace Risch.Tor.Adr20M2Statements

local notation "X" => Lvl.x 0

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

section Statements

-- U14 halve_realization: text of ADR 0020 Appendix C (route S, signed off 2026-11-21 as draft v2b)
theorem halve_realization {inp : HypInput} (hh : checkHalve inp = true)
    (R : HypRealization inp C L) :
    ∃ hB : ∀ z ∈ (Bh R), z′ ∈ (Bh R),
      letI := restrictDifferential (Bh R) hB
      ∃ R' : HypRealization (halve inp) C (Bh R),
        ((R'.srcVal : (Bh R)) : Scaled L (sH R)) = Scaled.of ((sH R) * R.srcVal) ∧
        IsAlgebraic (Bh R) (Scaled.of (R.ev X) : Scaled L (sH R)) ∧
        IntermediateField.adjoin (Bh R) {(Scaled.of (R.ev X) : Scaled L (sH R))} = ⊤ := by
  exact _root_.Risch.Tor.halve_realization hh R

example : type_of% @halve_realization.{0} = type_of% @_root_.Risch.Tor.halve_realization.{0} := rfl
#same_binders halve_realization _root_.Risch.Tor.halve_realization

-- U15 checkHalf_not_elementary: text of ADR 0020 Appendix C (route S, signed off 2026-11-21 as draft v2b)
theorem checkHalf_not_elementary {inp : HypInput} {c : TorHCert} (h : checkHalf inp c = true)
    (R : HypRealization inp C L) : ¬ HasElementaryIntegralAnyConstants L R.srcVal := by
  exact _root_.Risch.Tor.checkHalf_not_elementary h R

example : type_of% @checkHalf_not_elementary.{0} = type_of% @_root_.Risch.Tor.checkHalf_not_elementary.{0} := rfl
#same_binders checkHalf_not_elementary _root_.Risch.Tor.checkHalf_not_elementary

-- U16 rischTorH_sound: text of ADR 0020 Appendix C (route S, signed off 2026-11-21 as draft v2b)
theorem rischTorH_sound [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodH : HypInput → Option TorHCert) (inp : HypInput)
    (R : HypRealizationK K inp C L) :
    (rischTorH prodA prodL prodK prodT prodH inp).Holds R := by
  exact _root_.Risch.Tor.rischTorH_sound prodA prodL prodK prodT prodH inp R

example : type_of% @rischTorH_sound.{0} = type_of% @_root_.Risch.Tor.rischTorH_sound.{0} := rfl
#same_binders rischTorH_sound _root_.Risch.Tor.rischTorH_sound

-- U17 rischTorH_base: text of ADR 0020 Appendix C (route S, signed off 2026-11-21 as draft v2b)
theorem rischTorH_base (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodH : HypInput → Option TorHCert) (inp : HypInput) {r : TorResult K inp}
    (hr : rischTor prodA prodL prodK prodT inp = r) (hnr : ∀ a b c d, r ≠ .refused a b c d) :
    rischTorH prodA prodL prodK prodT prodH inp = .base r := by
  exact _root_.Risch.Tor.rischTorH_base prodA prodL prodK prodT prodH inp hr hnr

example : type_of% @rischTorH_base = type_of% @_root_.Risch.Tor.rischTorH_base := rfl
#same_binders rischTorH_base _root_.Risch.Tor.rischTorH_base

-- U18 rischTorH_refused_iff: text of ADR 0020 Appendix C (route S, signed off 2026-11-21 as draft v2b)
theorem rischTorH_refused_iff (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option TorCert) (prodH : HypInput → Option TorHCert) (inp : HypInput)
    {a b c d} (hr : rischTor prodA prodL prodK prodT inp = .refused a b c d) :
    (rischTorH prodA prodL prodK prodT prodH inp = .refused a b c d .noCertificate ↔
      prodH inp = none) ∧
    (∀ t, prodH inp = some t →
      (rischTorH prodA prodL prodK prodT prodH inp = .refused a b c d .checkFails ↔
        checkHalf inp t = false)) := by
  exact _root_.Risch.Tor.rischTorH_refused_iff prodA prodL prodK prodT prodH inp hr

example : type_of% @rischTorH_refused_iff = type_of% @_root_.Risch.Tor.rischTorH_refused_iff := rfl
#same_binders rischTorH_refused_iff _root_.Risch.Tor.rischTorH_refused_iff

-- U19 checkHalf_consistent: text of ADR 0020 Appendix C (route S, signed off 2026-11-21 as draft v2b)
theorem checkHalf_consistent [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorHCert}
    (h : checkHalf inp c = true) {cK : HypLogCertK K}
    (hK : checkCurve inp cK.toCert && checkSrcH inp && checkLogK inp cK = true) : False := by
  exact _root_.Risch.Tor.checkHalf_consistent h hK

example : type_of% @checkHalf_consistent = type_of% @_root_.Risch.Tor.checkHalf_consistent := rfl
#same_binders checkHalf_consistent _root_.Risch.Tor.checkHalf_consistent

-- U20 exists_realization_torH: text of ADR 0020 Appendix C (route S, signed off 2026-11-21 as draft v2b)
theorem exists_realization_torH [Algebra.IsAlgebraic ℚ K] {inp : HypInput} {c : TorHCert}
    (h : checkHalf inp c = true) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (σ : K →+* C) :
    ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra C L),
      Nonempty (HypRealizationK K inp C L) := by
  exact _root_.Risch.Tor.exists_realization_torH h C σ

example : type_of% @exists_realization_torH = type_of% @_root_.Risch.Tor.exists_realization_torH := rfl
#same_binders exists_realization_torH _root_.Risch.Tor.exists_realization_torH

end Statements

/-! ## T8–T12 and the statement helpers, pinned to their signed-off bodies by `rfl`

A change to any of these definitions stops this file compiling (as ADR 0032's check pins
`checkEis` and `checkCurveG`). -/

example : polyOf = fun (c : ℕ → ℚ) (n : ℕ) =>
    ((List.range (n + 1)).map fun i => (c i : Lvl 0) * X ^ i).sum := rfl

example : halfRat = fun (g : Lvl 0) =>
    polyOf (fun i => pcoeff g (2 * i)) (pdeg g / 2) /
      polyOf (fun i => dcoeff g (2 * i)) (ddeg g / 2) := rfl

example : xyTimesY = fun (g : Lvl 0) => XYExpr.mul (Risch.Route.lvlXY g) .y := rfl

example : halve = fun (inp : HypInput) =>
    let B' := halfRat inp.B / (2 * X)
    (⟨X * halfRat inp.P, xyTimesY B', 0, B'⟩ : HypInput) := rfl

example : checkHalve = fun (inp : HypInput) =>
    checkSrcH inp && decide (inp.A = 0) &&
    decide (subst (X ^ 2) (halfRat inp.P) = inp.P) &&
    decide (subst (X ^ 2) (halfRat inp.B) = inp.B) := rfl

example : checkHalf = fun (inp : HypInput) (c : TorHCert) =>
    checkCurve inp c.curve && checkHalve inp && checkTor (halve inp) c.tor := rfl

example {K : Type} [Field K] [DecidableEq K] [CharZero K]
    (prodA : HypInput → Option HypCert) (prodL : HypInput → Option HypLogCert)
    (prodK : HypInput → Option (HypLogCertK K)) (prodT : HypInput → Option TorCert)
    (prodH : HypInput → Option TorHCert) (inp : HypInput) :
    (rischTorH prodA prodL prodK prodT prodH inp : TorHResult K inp) =
      match rischTor prodA prodL prodK prodT inp with
      | .refused why whyLog whyK whyT =>
        match prodH inp with
        | none => .refused why whyLog whyK whyT .noCertificate
        | some c =>
          if h : checkHalf inp c = true then .notElementaryTorH c h
          else .refused why whyLog whyK whyT .checkFails
      | r => .base r := rfl

-- T12, the meaning, one `rfl` per constructor
example {inp : HypInput} (R : HypRealizationK K inp C L) (r : TorResult K inp) :
    (TorHResult.base r).Holds R = r.Holds R := rfl
example {inp : HypInput} (R : HypRealizationK K inp C L) (c : TorHCert) (h : checkHalf inp c = true) :
    (TorHResult.notElementaryTorH c h).Holds R =
      (inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal) := rfl
example {inp : HypInput} (R : HypRealizationK K inp C L) a b c d e :
    (TorHResult.refused a b c d e : TorHResult K inp).Holds R = True := rfl

-- the statement helpers
example : sqHom = substHom (X ^ 2) one_le_degX_sq := rfl
example {inp : HypInput} (R : HypRealization inp C L) : sH R = (2 * R.ev X)⁻¹ := rfl
example {inp : HypInput} (R : HypRealization inp C L) :
    Bh R = IntermediateField.adjoin C
      (Set.range (fun g => Scaled.of (R.ev (sqHom g))) ∪ {Scaled.of (R.ev X * R.y)}) := rfl

end Risch.Tor.Adr20M2Statements
