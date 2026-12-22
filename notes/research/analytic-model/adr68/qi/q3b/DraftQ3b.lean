import Risch.Display.Core
import Risch.Analytic.QI.Adm
import Risch.BuildK.Check

/-!
# ADR 0076 Q3b (draft, for sign-off): the display check on the built towers (`checkQ`)

ADR 0074's `checkT` encodes a display only in `ℚ(i)(E)`, `E = e^{iqx}`: no `x` outside trig, no exp or log. Every
answer of the ℚ(i) route in the tool has one of these, so none can pass `checkT`. `checkQ` is a sibling checker (`checkT`
and its signed statements are unchanged): it lowers `derivD(display) − integrand` with QI-D2's `lowerQ`, and accepts
when a checked tower representation of it (ADR 0018's `repOfK`, its certificate a witness) has value `0`, the
difference being admissible (QI-D8's `AdmQ`).

Proof plan of Q3b-S (all links proved in the library): `conds_defined`/`derivD_conds` (ADR 0074) give `DefinedAt` of
the difference; `lower_good`, `khyps_of_good` (option (a)) give `KHypsκ` at the point; `kbridgeκ` and `repOfK_sound`
give `φ(o.top) = mk(reading)`, so `o.top = 0` makes the reading's germ `0`; `lowerQ_real` makes the reading the real
difference near the point; `derivD_hasDerivAt` (D-S1) finishes.
-/

set_option autoImplicit false

namespace Risch.Display

open Risch Risch.Printed Risch.M2I Risch.Analytic.QI

/-- **Q3b-D1.** The difference the check builds, the display's derivative minus the integrand, in the order the
witness chooses (`intFirst`: the integrand first). The builder meets generators in order, and a later generator that is
a root of an earlier one (`e^{iu}` after `e^{2iu}`) is refused (`expRoot`), so either order can be the one that
builds. The value, a function of the input, does not depend on the order. -/
def diffQ (d : DForm) (fD : DExpr) (intFirst : Bool) : DExpr :=
  if intFirst then .add (.neg fD) (derivD d.main) else .add (derivD d.main) (.neg fD)

/-- **Q3b-W.** The witness: the order, and the builder's certificate for the difference in that order. -/
structure CheckQW where
  intFirst : Bool
  rc : RepCertK

/-- **Q3b-D2.** The tower check: no root sums, the difference admissible (`AdmQ`), its lowering over `ℚ(i)` exists,
and the witness's certificate represents it (`repOfK`) with value `0`. -/
def checkQ (d : DForm) (fD : DExpr) (w : CheckQW) : Bool :=
  d.sums.isEmpty && AdmQ (diffQ d fD w.intFirst) &&
    match lowerQ ιI (diffQ d fD w.intFirst) with
    | none => false
    | some k =>
      match repOfK k w.rc with
      | .ok o => decide (o.top = 0)
      | .error _ => false

/-- **Q3b-S.** A display `checkQ` accepts (for any witness `w`) is an antiderivative of the integrand at every point
where the display's and the integrand's conditions (`defCond`) hold: ADR 0074 D-S3T's reading. -/
theorem checkQ_antiderivOn (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {w : CheckQW} (h : checkQ d fD w = true)
    {I : Set ℝ} (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD)) :
    d.AntiderivOn env (fun t => fD.val env t) I := by
  sorry

end Risch.Display
