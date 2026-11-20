import Risch.Route.EvenPart

/-!
# ADR 0011 amendment A's signed-off statements, machine-checked against the repository

The statements of ADR 0011 amendment A (signed off by the lead 2026-11-20, draft v2; the build's
`[CharZero C]` on the routed readings and `HoldsOdd`/S-E3 as `Holds ↔ HoldsOdd` signed off the same
day): S-E1 `baseInt_check`, S-E2 `certVal_baseInt`, S-E3 `holds_iff_holdsOdd` (×3), S-E5
`rischHyp_norm_origA`, S-E7a `HypBFull.val_toK`, S-E7b `fullCert_val` (×6), S-E7c
`fullCert_isSome_iff` (×6), S-E7d the entry points' `…_fullCert` (×6). Each copy is the
repository's text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as ADR 0042's check).
(S-E4, S-E3′ and S-E6 are identities at build and are not restated: the ADR, "Build".)

**Body pins** (review L-2): the three amended `Holds` bodies (E7, F5, L5) written out with
`certVal C R.ev (baseInt inp.A)`, every other clause of them, the pre-amendment bodies
`HoldsOdd`, D-E1 `baseInt`, D-E2 (every `fullCert` per constructor, `toK`, the three `val`s), each
`Iff.rfl` or `rfl`, so a changed body fails to compile even when its type is unchanged. **The
routed readings** `hypReads` (ADR 0014 F6), `hypBReads`, `hypKReads` (ADR 0017 E7–E8) with
`[CharZero C]`: copies compared with the repository's by `rfl` (type and body).

Negative controls: `scripts/test_adr11A_statements.py`. Docstrings are not compared.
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
set_option linter.unusedSectionVars false

universe u

namespace Adr11ACheck

open Risch Risch.Run Risch.G0 Risch.G0K Risch.Hyp Risch.HypK Risch.Route Risch.Hyp.EvenPart
open scoped Differential


/-! ## Body pins (review L-2 and the definitions D-E1, D-E2, D-E3), each `Iff.rfl` or `rfl` -/

section Pins

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- D-E1: `baseInt`
example (A : Lvl 0) : baseInt A = (match risch Tower.base A with
    | .integral ic _ => ic
    | _ => ⟨0, [], []⟩) := rfl

-- D-E3 (the three amended bodies, L-2), written out with `certVal` and `baseInt`
example {inp : HypInput} (R : HypRealization inp C L) (c : HypCert) (h hb) :
    HypResult.Holds R (.integral c h hb) ↔ (inp.src.hasGen = false ∧
      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev (c.h + c.lin.solVal) * R.y)′) := Iff.rfl
example {inp : HypInput} (R : HypRealization inp C L) (c : HypCert) (h hl) :
    HypResult.Holds R (.notElementary c h hl) ↔
      (inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal) := Iff.rfl
example {inp : HypInput} (R : HypRealization inp C L) (why) :
    HypResult.Holds R (.refused why) ↔ True := Iff.rfl
example {inp : HypInput} (R : HypRealization inp C L) (r : HypResult inp) :
    HypBResult.Holds R (.stage2a r) ↔ r.Holds R := Iff.rfl
example {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) (h) :
    HypBResult.Holds R (.integralLog c h) ↔ (inp.src.hasGen = false ∧
      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.ev c.w * R.y)′ +
        (c.logs.map fun l => ((l.c : ℚ) : L) *
          (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
            Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum) := Iff.rfl
example {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) (c₂ : HypCert) (h hl) :
    HypBResult.Holds R (.notElementaryLog c c₂ h hl) ↔
      (inp.src.hasGen = false ∧
        R.srcVal = R.ev inp.A + R.ev (remInput inp c).B * R.y + (R.ev c.w * R.y)′ + c.logVal R ∧
        R.ev (remInput inp c).B * R.y =
          (R.ev c₂.h * R.y)′ + R.ev (crOf (remInput inp c) c₂) / R.y ∧
        ¬ HasElementaryIntegralAnyConstants L (R.ev (crOf (remInput inp c) c₂) / R.y) ∧
        ¬ HasElementaryIntegralAnyConstants L R.srcVal) := Iff.rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : HypBResult inp) :
    HypKResult.Holds R (.base r) ↔ r.Holds R.toHypRealization := Iff.rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (c : HypLogCertK K) (h) :
    HypKResult.Holds R (.integralLogK c h) ↔ (inp.src.hasGen = false ∧
      R.srcVal = certVal C R.ev (baseInt inp.A) + (R.evK c.w * R.y)′ +
        (c.logs.map fun l => R.evK (LvlK.const l.c) *
          (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
            Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))).sum) := Iff.rfl

-- `HoldsOdd`: the pre-amendment bodies, verbatim (S-E3's right side)
example {inp : HypInput} (R : HypRealization inp C L) (c : HypCert) (h hb) :
    HypResult.HoldsOdd R (.integral c h hb) ↔ (inp.src.hasGen = false ∧
      R.srcVal = R.ev inp.A + ((R.ev c.h + R.ev c.lin.solVal) * R.y)′) := Iff.rfl
example {inp : HypInput} (R : HypRealization inp C L) (c : HypCert) (h hl) :
    HypResult.HoldsOdd R (.notElementary c h hl) ↔
      (inp.src.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal) := Iff.rfl
example {inp : HypInput} (R : HypRealization inp C L) (r : HypResult inp) :
    HypBResult.HoldsOdd R (.stage2a r) ↔ r.HoldsOdd R := Iff.rfl
example {inp : HypInput} (R : HypRealization inp C L) (c : HypLogCert) (h) :
    HypBResult.HoldsOdd R (.integralLog c h) ↔
      (inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + (R.ev c.w * R.y)′ + c.logVal R) := Iff.rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : HypBResult inp) :
    HypKResult.HoldsOdd R (.base r) ↔ r.HoldsOdd R.toHypRealization := Iff.rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (c : HypLogCertK K) (h) :
    HypKResult.HoldsOdd R (.integralLogK c h) ↔
      (inp.src.hasGen = false ∧ R.srcVal = R.ev inp.A + (R.evK c.w * R.y)′ + c.logValK R) := Iff.rfl

-- D-E2: the complete certificates, per constructor
example {inp : HypInput} (c : HypCert) (h hb) :
    (HypResult.integral (inp := inp) c h hb).fullCert = some ⟨baseInt inp.A, c.h + c.lin.solVal⟩ := rfl
example {inp : HypInput} (c : HypCert) (h hl) :
    (HypResult.notElementary (inp := inp) c h hl).fullCert = none := rfl
example {inp : HypInput} (c : HypCert) (h hb) :
    (HypBResult.stage2a (HypResult.integral (inp := inp) c h hb)).fullCert =
      some ⟨baseInt inp.A, c.h + c.lin.solVal, []⟩ := rfl
example {inp : HypInput} (c : HypLogCert) (h) :
    (HypBResult.integralLog (inp := inp) c h).fullCert = some ⟨baseInt inp.A, c.w, c.logs⟩ := rfl
example {inp : HypInput} (c : HypLogCert) (c₂ : HypCert) (h hl) :
    (HypBResult.notElementaryLog (inp := inp) c c₂ h hl).fullCert = none := rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} (r : HypBResult inp) :
    (HypKResult.base (K := K) r).fullCert = r.fullCert.map HypBFull.toK := rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} (c : HypLogCertK K) (h) :
    (HypKResult.integralLogK (inp := inp) c h).fullCert = some ⟨baseInt inp.A, c.w, c.logs⟩ := rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} (f : HypBFull inp) :
    f.toK (K := K) = ⟨f.base, Risch.G0K.ofQ f.w,
      f.logs.map fun l => ⟨((l.c : ℚ) : K), Risch.G0K.ofQ l.a, Risch.G0K.ofQ l.b⟩⟩ := rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput} (r : HypKResult K inp) :
    (Risch.Tor.TorResult.base r).fullCert = r.fullCert := rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (r : Risch.Tor.TorResult K inp) : (Risch.Jac.JacResult.base r).fullCert = r.fullCert := rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (r : Risch.Jac.JacResult K inp) : (Risch.JacK.KResult.jac r).fullCert = r.fullCert := rfl

-- D-E2: the values
example {inp : HypInput} (R : HypRealization inp C L) (f : HypFull inp) :
    HypFull.val R f = certVal C R.ev f.base + (R.ev f.odd * R.y)′ := rfl
example {inp : HypInput} (R : HypRealization inp C L) (f : HypBFull inp) :
    HypBFull.val R f = certVal C R.ev f.base + (R.ev f.w * R.y)′ +
      (f.logs.map fun l => ((l.c : ℚ) : L) *
        (Differential.logDeriv (R.ev l.a + R.ev l.b * R.y) -
          Differential.logDeriv (R.ev l.a - R.ev l.b * R.y))).sum := rfl
example {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (f : HypKFull K inp) :
    HypKFull.val R f = certVal C R.ev f.base + (R.evK f.w * R.y)′ +
      (f.logs.map fun l => R.evK (LvlK.const l.c) *
        (Differential.logDeriv (R.evK l.a + R.evK l.b * R.y) -
          Differential.logDeriv (R.evK l.a - R.evK l.b * R.y))).sum := rfl

end Pins

/-! ## The routed readings' signatures (`[CharZero C]` added, signed off 2026-11-20): copies of
F6 and E7–E8, compared with the repository's (type and body) by `rfl` -/

section Reads

variable {L : Type u} [Field L] [Differential L]

def hypReadsC (C : Type u) [Field C] [CharZero C] [Algebra C L] (inp : HypInput) (r : HypResult inp)
    (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.Holds R

def hypBReadsC (C : Type u) [Field C] [CharZero C] [Algebra C L] (inp : HypInput) (r : HypBResult inp)
    (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealization inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealization inp C K, ((R.srcVal : K) : L) = v → r.Holds R

def hypKReadsC (C : Type u) [Field C] [CharZero C] [Algebra C L] (o : HypKOffer) (inp : HypInput)
    (r : HypKResult (QF o.d) inp) (v : L) : Prop :=
  (∃ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
      letI : Differential K := restrictDifferential K hK
      ∃ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v) ∧
  ∀ (K : IntermediateField C L) (hK : ∀ z ∈ K, z′ ∈ K),
    letI : Differential K := restrictDifferential K hK
    ∀ R : HypRealizationK (QF o.d) inp C K, ((R.srcVal : K) : L) = v → r.Holds R

end Reads

example : @hypReadsC.{u} = @Risch.Route.hypReads.{u} := rfl
example : @hypBReadsC.{u} = @Risch.Route.hypBReads.{u} := rfl
example : @hypKReadsC.{u} = @Risch.Route.hypKReads.{u} := rfl

section SecU

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- baseInt_check (Risch/Hyp/EvenPart.lean)
theorem baseInt_check (A : Lvl 0) : checkTowerIntegral Tower.base A (baseInt A) = true := by
  apply _root_.Risch.Hyp.EvenPart.baseInt_check <;> assumption
example : type_of% @baseInt_check = type_of% @_root_.Risch.Hyp.EvenPart.baseInt_check := rfl
#same_binders baseInt_check _root_.Risch.Hyp.EvenPart.baseInt_check

-- certVal_baseInt (Risch/Hyp/EvenPart.lean)
theorem certVal_baseInt (ev : Lvl 0 →+* L) (hx : (ev (Lvl.x 0))′ = 1)
    (hconst : ∀ c : C, (algebraMap C L c)′ = 0) (A : Lvl 0) :
    certVal C ev (baseInt A) = ev A := by
  apply _root_.Risch.Hyp.EvenPart.certVal_baseInt <;> assumption
example : type_of% @certVal_baseInt.{u} = type_of% @_root_.Risch.Hyp.EvenPart.certVal_baseInt.{u} := rfl
#same_binders certVal_baseInt _root_.Risch.Hyp.EvenPart.certVal_baseInt

-- HypResult.holds_iff_holdsOdd (Risch/Hyp/EvenPart.lean)
theorem HypResult.holds_iff_holdsOdd {inp : HypInput} (R : HypRealization inp C L)
    (r : HypResult inp) : r.Holds R ↔ r.HoldsOdd R := by
  apply _root_.Risch.Hyp.EvenPart.HypResult.holds_iff_holdsOdd <;> assumption
example : type_of% @HypResult.holds_iff_holdsOdd.{u} = type_of% @_root_.Risch.Hyp.EvenPart.HypResult.holds_iff_holdsOdd.{u} := rfl
#same_binders HypResult.holds_iff_holdsOdd _root_.Risch.Hyp.EvenPart.HypResult.holds_iff_holdsOdd

-- HypBResult.holds_iff_holdsOdd (Risch/Hyp/EvenPartB.lean)
theorem HypBResult.holds_iff_holdsOdd {inp : HypInput} (R : HypRealization inp C L)
    (r : HypBResult inp) : r.Holds R ↔ r.HoldsOdd R := by
  apply _root_.Risch.Hyp.EvenPart.HypBResult.holds_iff_holdsOdd <;> assumption
example : type_of% @HypBResult.holds_iff_holdsOdd.{u} = type_of% @_root_.Risch.Hyp.EvenPart.HypBResult.holds_iff_holdsOdd.{u} := rfl
#same_binders HypBResult.holds_iff_holdsOdd _root_.Risch.Hyp.EvenPart.HypBResult.holds_iff_holdsOdd

-- HypKResult.holds_iff_holdsOdd (Risch/HypK/EvenPart.lean)
theorem HypKResult.holds_iff_holdsOdd {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (R : HypRealizationK K inp C L) (r : HypKResult K inp) :
    r.Holds R ↔ r.HoldsOdd R := by
  apply _root_.Risch.Hyp.EvenPart.HypKResult.holds_iff_holdsOdd <;> assumption
example : type_of% @HypKResult.holds_iff_holdsOdd.{u} = type_of% @_root_.Risch.Hyp.EvenPart.HypKResult.holds_iff_holdsOdd.{u} := rfl
#same_binders HypKResult.holds_iff_holdsOdd _root_.Risch.Hyp.EvenPart.HypKResult.holds_iff_holdsOdd

-- HypBFull.val_toK (Risch/HypK/EvenPart.lean)
omit [IsAlgClosed C] in
theorem HypBFull.val_toK {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (f : HypBFull inp) :
    HypKFull.val R (f.toK (K := K)) = HypBFull.val R.toHypRealization f := by
  apply _root_.Risch.Hyp.EvenPart.HypBFull.val_toK <;> assumption
example : type_of% @HypBFull.val_toK.{u} = type_of% @_root_.Risch.Hyp.EvenPart.HypBFull.val_toK.{u} := rfl
#same_binders HypBFull.val_toK _root_.Risch.Hyp.EvenPart.HypBFull.val_toK

-- HypResult.fullCert_val (Risch/Hyp/EvenPart.lean)
omit [IsAlgClosed C] in
theorem HypResult.fullCert_val {inp : HypInput} (R : HypRealization inp C L) (r : HypResult inp)
    (h : r.Holds R) {f : HypFull inp} (hf : r.fullCert = some f) : R.srcVal = HypFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.HypResult.fullCert_val <;> assumption
example : type_of% @HypResult.fullCert_val.{u} = type_of% @_root_.Risch.Hyp.EvenPart.HypResult.fullCert_val.{u} := rfl
#same_binders HypResult.fullCert_val _root_.Risch.Hyp.EvenPart.HypResult.fullCert_val

-- HypBResult.fullCert_val (Risch/Hyp/EvenPartB.lean)
omit [IsAlgClosed C] in
theorem HypBResult.fullCert_val {inp : HypInput} (R : HypRealization inp C L) (r : HypBResult inp)
    (h : r.Holds R) {f : HypBFull inp} (hf : r.fullCert = some f) :
    R.srcVal = HypBFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.HypBResult.fullCert_val <;> assumption
example : type_of% @HypBResult.fullCert_val.{u} = type_of% @_root_.Risch.Hyp.EvenPart.HypBResult.fullCert_val.{u} := rfl
#same_binders HypBResult.fullCert_val _root_.Risch.Hyp.EvenPart.HypBResult.fullCert_val

-- HypKResult.fullCert_val (Risch/HypK/EvenPart.lean)
omit [IsAlgClosed C] in
theorem HypKResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : HypKResult K inp) (h : r.Holds R) {f : HypKFull K inp}
    (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.HypKResult.fullCert_val <;> assumption
example : type_of% @HypKResult.fullCert_val.{u} = type_of% @_root_.Risch.Hyp.EvenPart.HypKResult.fullCert_val.{u} := rfl
#same_binders HypKResult.fullCert_val _root_.Risch.Hyp.EvenPart.HypKResult.fullCert_val

-- TorResult.fullCert_val (Risch/Route/EvenPart.lean)
omit [IsAlgClosed C] in
theorem TorResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : Risch.Tor.TorResult K inp) (h : r.Holds R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.TorResult.fullCert_val <;> assumption
example : type_of% @TorResult.fullCert_val.{u} = type_of% @_root_.Risch.Hyp.EvenPart.TorResult.fullCert_val.{u} := rfl
#same_binders TorResult.fullCert_val _root_.Risch.Hyp.EvenPart.TorResult.fullCert_val

end SecU

section SecZ

variable {C₀ L₀ : Type} [Field C₀] [IsAlgClosed C₀] [CharZero C₀] [Field L₀] [Differential L₀]
  [Algebra C₀ L₀]

-- JacResult.fullCert_val (Risch/Route/EvenPart.lean)
omit [IsAlgClosed C₀] in
theorem JacResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.Jac.JacResult K inp) (h : r.Holds R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.JacResult.fullCert_val <;> assumption
example : type_of% @JacResult.fullCert_val = type_of% @_root_.Risch.Hyp.EvenPart.JacResult.fullCert_val := rfl
#same_binders JacResult.fullCert_val _root_.Risch.Hyp.EvenPart.JacResult.fullCert_val

-- KResult.fullCert_val (Risch/Route/EvenPart.lean)
omit [IsAlgClosed C₀] in
theorem KResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.JacK.KResult K inp) (h : r.Holds R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.KResult.fullCert_val <;> assumption
example : type_of% @KResult.fullCert_val = type_of% @_root_.Risch.Hyp.EvenPart.KResult.fullCert_val := rfl
#same_binders KResult.fullCert_val _root_.Risch.Hyp.EvenPart.KResult.fullCert_val

end SecZ

section SecU

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- HypResult.fullCert_isSome_iff (Risch/Hyp/EvenPart.lean)
theorem HypResult.fullCert_isSome_iff {inp : HypInput} (r : HypResult inp) :
    r.fullCert.isSome ↔ ∃ c hc hb, r = .integral c hc hb := by
  apply _root_.Risch.Hyp.EvenPart.HypResult.fullCert_isSome_iff <;> assumption
example : type_of% @HypResult.fullCert_isSome_iff = type_of% @_root_.Risch.Hyp.EvenPart.HypResult.fullCert_isSome_iff := rfl
#same_binders HypResult.fullCert_isSome_iff _root_.Risch.Hyp.EvenPart.HypResult.fullCert_isSome_iff

-- HypBResult.fullCert_isSome_iff (Risch/Hyp/EvenPartB.lean)
theorem HypBResult.fullCert_isSome_iff {inp : HypInput} (r : HypBResult inp) :
    r.fullCert.isSome ↔
      (∃ c hc hb, r = .stage2a (.integral c hc hb)) ∨ ∃ c hc, r = .integralLog c hc := by
  apply _root_.Risch.Hyp.EvenPart.HypBResult.fullCert_isSome_iff <;> assumption
example : type_of% @HypBResult.fullCert_isSome_iff = type_of% @_root_.Risch.Hyp.EvenPart.HypBResult.fullCert_isSome_iff := rfl
#same_binders HypBResult.fullCert_isSome_iff _root_.Risch.Hyp.EvenPart.HypBResult.fullCert_isSome_iff

-- HypKResult.fullCert_isSome_iff (Risch/HypK/EvenPart.lean)
theorem HypKResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : HypKResult K inp) :
    r.fullCert.isSome ↔
      (∃ r', r = .base r' ∧ r'.fullCert.isSome) ∨ ∃ c hc, r = .integralLogK c hc := by
  apply _root_.Risch.Hyp.EvenPart.HypKResult.fullCert_isSome_iff <;> assumption
example : type_of% @HypKResult.fullCert_isSome_iff = type_of% @_root_.Risch.Hyp.EvenPart.HypKResult.fullCert_isSome_iff := rfl
#same_binders HypKResult.fullCert_isSome_iff _root_.Risch.Hyp.EvenPart.HypKResult.fullCert_isSome_iff

-- TorResult.fullCert_isSome_iff (Risch/Route/EvenPart.lean)
theorem TorResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.Tor.TorResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .base r' ∧ r'.fullCert.isSome := by
  apply _root_.Risch.Hyp.EvenPart.TorResult.fullCert_isSome_iff <;> assumption
example : type_of% @TorResult.fullCert_isSome_iff = type_of% @_root_.Risch.Hyp.EvenPart.TorResult.fullCert_isSome_iff := rfl
#same_binders TorResult.fullCert_isSome_iff _root_.Risch.Hyp.EvenPart.TorResult.fullCert_isSome_iff

-- JacResult.fullCert_isSome_iff (Risch/Route/EvenPart.lean)
theorem JacResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.Jac.JacResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .base r' ∧ r'.fullCert.isSome := by
  apply _root_.Risch.Hyp.EvenPart.JacResult.fullCert_isSome_iff <;> assumption
example : type_of% @JacResult.fullCert_isSome_iff = type_of% @_root_.Risch.Hyp.EvenPart.JacResult.fullCert_isSome_iff := rfl
#same_binders JacResult.fullCert_isSome_iff _root_.Risch.Hyp.EvenPart.JacResult.fullCert_isSome_iff

-- KResult.fullCert_isSome_iff (Risch/Route/EvenPart.lean)
theorem KResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.JacK.KResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .jac r' ∧ r'.fullCert.isSome := by
  apply _root_.Risch.Hyp.EvenPart.KResult.fullCert_isSome_iff <;> assumption
example : type_of% @KResult.fullCert_isSome_iff = type_of% @_root_.Risch.Hyp.EvenPart.KResult.fullCert_isSome_iff := rfl
#same_binders KResult.fullCert_isSome_iff _root_.Risch.Hyp.EvenPart.KResult.fullCert_isSome_iff

-- rischHyp_fullCert (Risch/Route/EvenPart.lean)
theorem rischHyp_fullCert (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) {f : HypFull inp} (hf : (rischHyp prod inp).fullCert = some f) :
    R.srcVal = HypFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.rischHyp_fullCert <;> assumption
example : type_of% @rischHyp_fullCert.{u} = type_of% @_root_.Risch.Hyp.EvenPart.rischHyp_fullCert.{u} := rfl
#same_binders rischHyp_fullCert _root_.Risch.Hyp.EvenPart.rischHyp_fullCert

-- rischHypB_fullCert (Risch/Route/EvenPart.lean)
theorem rischHypB_fullCert (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) :
    R.srcVal = HypBFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.rischHypB_fullCert <;> assumption
example : type_of% @rischHypB_fullCert.{u} = type_of% @_root_.Risch.Hyp.EvenPart.rischHypB_fullCert.{u} := rfl
#same_binders rischHypB_fullCert _root_.Risch.Hyp.EvenPart.rischHypB_fullCert

-- rischHypK_fullCert (Risch/Route/EvenPart.lean)
theorem rischHypK_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (R : HypRealizationK K inp C L) {f : HypKFull K inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) : R.srcVal = HypKFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.rischHypK_fullCert <;> assumption
example : type_of% @rischHypK_fullCert.{u} = type_of% @_root_.Risch.Hyp.EvenPart.rischHypK_fullCert.{u} := rfl
#same_binders rischHypK_fullCert _root_.Risch.Hyp.EvenPart.rischHypK_fullCert

-- rischTor_fullCert (Risch/Route/EvenPart.lean)
theorem rischTor_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (inp : HypInput) (R : HypRealizationK K inp C L)
    {f : HypKFull K inp} (hf : (Risch.Tor.rischTor prodA prodL prodK prodT inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.rischTor_fullCert <;> assumption
example : type_of% @rischTor_fullCert.{u} = type_of% @_root_.Risch.Hyp.EvenPart.rischTor_fullCert.{u} := rfl
#same_binders rischTor_fullCert _root_.Risch.Hyp.EvenPart.rischTor_fullCert

end SecU

section SecZ

variable {C₀ L₀ : Type} [Field C₀] [IsAlgClosed C₀] [CharZero C₀] [Field L₀] [Differential L₀]
  [Algebra C₀ L₀]

-- rischJac_fullCert (Risch/Route/EvenPart.lean)
theorem rischJac_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (prodR : HypInput → Option Risch.Tor.TorCert)
    (b : Risch.Jac.SearchBounds) (inp : HypInput) (R : HypRealizationK K inp C₀ L₀)
    {f : HypKFull K inp}
    (hf : (Risch.Jac.rischJac prodA prodL prodK prodT prodR b inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.rischJac_fullCert <;> assumption
example : type_of% @rischJac_fullCert = type_of% @_root_.Risch.Hyp.EvenPart.rischJac_fullCert := rfl
#same_binders rischJac_fullCert _root_.Risch.Hyp.EvenPart.rischJac_fullCert

-- rischK_fullCert (Risch/Route/EvenPart.lean)
theorem rischK_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (prodR : HypInput → Option Risch.Tor.TorCert)
    (b : Risch.Jac.SearchBounds) (bK : Risch.JacK.KBounds) (inp : HypInput)
    (R : HypRealizationK K inp C₀ L₀) {f : HypKFull K inp}
    (hf : (Risch.JacK.rischK prodA prodL prodK prodT prodR b bK inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f := by
  apply _root_.Risch.Hyp.EvenPart.rischK_fullCert <;> assumption
example : type_of% @rischK_fullCert = type_of% @_root_.Risch.Hyp.EvenPart.rischK_fullCert := rfl
#same_binders rischK_fullCert _root_.Risch.Hyp.EvenPart.rischK_fullCert

end SecZ

section SecU

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

-- rischHyp_norm_origA (Risch/Route/EvenPart.lean)
theorem rischHyp_norm_origA {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prod : HypInput → Option HypCert) (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C L) :
    match rischHyp prod (nq.q.toHyp s) with
    | .integral c .. => p.src.f.hasGen = false ∧
        R.srcVal = certVal C R.ev (baseInt s.A) +
          (((R.ev c.h + R.ev c.lin.solVal) / R.ev nq.g) * R.y)′
    | .notElementary .. => p.src.f.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
    | .refused _ => True := by
  apply _root_.Risch.Hyp.EvenPart.rischHyp_norm_origA <;> assumption
example : type_of% @rischHyp_norm_origA.{u} = type_of% @_root_.Risch.Hyp.EvenPart.rischHyp_norm_origA.{u} := rfl
#same_binders rischHyp_norm_origA _root_.Risch.Hyp.EvenPart.rischHyp_norm_origA

end SecU


end Adr11ACheck
