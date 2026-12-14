import Risch

/-!
# ADR 0065 C1's statements (draft, for sign-off), machine-checked against the repository

Each copy is the proposed text, proved by the repository lemma of the same name, plus
`type_of% copy = type_of% repo := rfl` and `#same_binders copy repo` (as `Test/Adr25Statements.lean`). If a
repository statement drifts from its text, this file stops compiling. Negative control:
`scripts/test_adr65_statements.py`. Docstrings are not compared.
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


namespace Adr65Check

open Risch.GC CompPoly Risch.GC.R2

section K
variable {K : Type} [Field K] [DecidableEq K]

-- round2_total (§11.7, T1–T6): proposed for sign-off
theorem round2_total [CharZero K] {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hd : discOf C (powBasis C.n) ≠ 0) : ∃ B c, finite C = some (B, c) ∧ checkMax C B c = true := by
  exact _root_.Risch.GC.R2.round2_total hn hl hd

example : type_of% @round2_total = type_of% @_root_.Risch.GC.R2.round2_total := rfl
#same_binders round2_total _root_.Risch.GC.R2.round2_total

-- round2_total_at (§11.7, T7): proposed for sign-off
theorem round2_total_at [CharZero K] {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hd : discOf C.atInf (powBasis C.n) ≠ 0) :
    ∃ B c, atInfinity C = some (B, c) ∧ checkMaxAt C.atInf B c = true := by
  exact _root_.Risch.GC.R2.round2_total_at hn hl hd

example : type_of% @round2_total_at = type_of% @_root_.Risch.GC.R2.round2_total_at := rfl
#same_binders round2_total_at _root_.Risch.GC.R2.round2_total_at

-- checkConstants_sound (§11.5, refusal row): proposed for sign-off
theorem checkConstants_sound (C : Curve K) (c : List (CPolynomial K)) (m : CPolynomial K) (h : checkConstants C c m = true) :
    ¬ AbsIrr C := by
  exact _root_.Risch.GC.R2.checkConstants_sound C c m h

example : type_of% @checkConstants_sound = type_of% @_root_.Risch.GC.R2.checkConstants_sound := rfl
#same_binders checkConstants_sound _root_.Risch.GC.R2.checkConstants_sound

-- accept_sound (§11.5, acceptance row): proposed for sign-off
theorem accept_sound [CharZero K] (C : Curve K) (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K)
    (mci : MaxCert K) (δ : List ℤ) (h : AC.checkAccept C B mc Bi mci δ = true) : AbsIrr C := by
  exact _root_.Risch.GC.AC.accept_sound C B mc Bi mci δ h

example : type_of% @accept_sound = type_of% @_root_.Risch.GC.AC.accept_sound := rfl
#same_binders accept_sound _root_.Risch.GC.AC.accept_sound

-- span_eq_integralClosure_red (L2, D-C1-3): proposed for sign-off
theorem span_eq_integralClosure_red (C : Curve K) (B : OrderBasis K) (c : MaxCert K)
    (h : checkMax C B c = true) :
    B.spanR C = (integralClosure (Polynomial K) (FF C)).toSubmodule := by
  exact _root_.Risch.GC.KR.span_eq_integralClosure_red C B c h

example : type_of% @span_eq_integralClosure_red = type_of% @_root_.Risch.GC.KR.span_eq_integralClosure_red := rfl
#same_binders span_eq_integralClosure_red _root_.Risch.GC.KR.span_eq_integralClosure_red

-- discOf_powBasis_ne_zero (T9's Step 0): proposed for sign-off
theorem discOf_powBasis_ne_zero {C : Curve K} [CharZero K] (hA : AbsIrr C) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) : discOf C (powBasis C.n) ≠ 0 := by
  exact _root_.Risch.GC.R2.discOf_powBasis_ne_zero hA hn hl

example : type_of% @discOf_powBasis_ne_zero = type_of% @_root_.Risch.GC.R2.discOf_powBasis_ne_zero := rfl
#same_binders discOf_powBasis_ne_zero _root_.Risch.GC.R2.discOf_powBasis_ne_zero

end K

section L1
variable {K L : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L] (φ : K →+* L)

-- checkMax_map (L1): proposed for sign-off
theorem checkMax_map (C : Curve K) (B : OrderBasis K) (c : MaxCert K) :
    checkMax (CM.mapC φ C) (CM.mapB φ B) (CM.mapMC φ c) = checkMax C B c := by
  exact _root_.Risch.GC.CM.checkMax_map φ C B c

example : type_of% @checkMax_map = type_of% @_root_.Risch.GC.CM.checkMax_map := rfl
#same_binders checkMax_map _root_.Risch.GC.CM.checkMax_map

-- checkMaxAt_atInf_map (L1 at infinity): proposed for sign-off
theorem checkMaxAt_atInf_map (C : Curve K) (B : OrderBasis K) (c : MaxCert K) :
    checkMaxAt (CM.mapC φ C).atInf (CM.mapB φ B) (CM.mapMC φ c) = checkMaxAt C.atInf B c := by
  exact _root_.Risch.GC.CM.checkMaxAt_atInf_map φ C B c

example : type_of% @checkMaxAt_atInf_map = type_of% @_root_.Risch.GC.CM.checkMaxAt_atInf_map := rfl
#same_binders checkMaxAt_atInf_map _root_.Risch.GC.CM.checkMaxAt_atInf_map

end L1

section T9
variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

-- absIrrDecide_complete (§11.4 T9; pinned before C1's gate, the lead's condition of 2026-12-13)
theorem absIrrDecide_complete {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n) (hA : AbsIrr C) :
    ∃ B mc Bi mci δ, absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true := by
  exact _root_.Risch.GC.R2.absIrrDecide_complete hn hl hA

example : type_of% @absIrrDecide_complete = type_of% @_root_.Risch.GC.R2.absIrrDecide_complete := rfl
#same_binders absIrrDecide_complete _root_.Risch.GC.R2.absIrrDecide_complete

end T9

end Adr65Check
