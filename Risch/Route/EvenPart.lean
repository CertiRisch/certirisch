import Risch.Route.Run3
import Risch.Tor.Run
import Risch.Jac.Sound
import Risch.JacK.SoundK
import Risch.HypK.EvenPart

/-!
# ADR 0011 amendment A (signed off 2026-11-20): the wrappers and the entry points

- **D-E2 (v2)** `fullCert` for Tor (ADR 0020), Jac (ADR 0023) and JacK (ADR 0027), whose `integral`
  answers are HypK's (`.base`/`.jac`);
- **S-E7b, S-E7c** for them; **S-E7d**: for any producers and in every realization, the complete
  certificate of an entry point's answer has the source as its value (Hyp, HypB, HypK, Tor, Jac,
  JacK);
- **S-E5** `rischHyp_norm_origA`: W5 (kept, decision 3) with the even part integrated.

At the build, the draft's S-E4 (`rischHyp_soundA` etc.), S-E3′ (`TorResult.holdsA_iff` etc.) and
S-E6 (`hypReads_iff` etc.) became identities: the amended meanings are now the bodies of the
signed-off `Holds` (decision 2), which T7, J12, K11 and the routed readings cite unchanged. Their
content is S-E3 (`holds_iff_holdsOdd`, ×3).
-/

universe u

namespace Risch.Hyp.EvenPart

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK Risch.Route
open scoped Differential

/-- **D-E2 (v2, review M-1).** Tor's (ADR 0020): its `integral` answers are HypK's (`.base`). -/
def _root_.Risch.Tor.TorResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} : Risch.Tor.TorResult K inp → Option (HypKFull K inp)
  | .base r => r.fullCert
  | _ => none

/-- **D-E2 (v2, review M-1).** Jac's (ADR 0023): its `integral` answers are Tor's (`.base`). -/
def _root_.Risch.Jac.JacResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} : Risch.Jac.JacResult K inp → Option (HypKFull K inp)
  | .base r => r.fullCert
  | _ => none

/-- **D-E2 (v2, review M-1).** JacK's (ADR 0027): its `integral` answers are Jac's (`.jac`). -/
def _root_.Risch.JacK.KResult.fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} : Risch.JacK.KResult K inp → Option (HypKFull K inp)
  | .jac r => r.fullCert
  | _ => none

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

omit [IsAlgClosed C] in
/-- **S-E7b (Tor).** -/
theorem TorResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C L) (r : Risch.Tor.TorResult K inp) (h : r.Holds R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | base r => exact HypKResult.fullCert_val R r h hf
  | notElementaryTor c hc => simp [Risch.Tor.TorResult.fullCert] at hf
  | refused why whyLog whyK whyT => simp [Risch.Tor.TorResult.fullCert] at hf

/-- **S-E7c (Tor).** -/
theorem TorResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.Tor.TorResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .base r' ∧ r'.fullCert.isSome := by
  cases r <;> simp [Risch.Tor.TorResult.fullCert]

/-- **S-E7c (Jac).** -/
theorem JacResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.Jac.JacResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .base r' ∧ r'.fullCert.isSome := by
  cases r <;> simp [Risch.Jac.JacResult.fullCert]

/-- **S-E7c (JacK).** -/
theorem KResult.fullCert_isSome_iff {K : Type} [Field K] [DecidableEq K] [CharZero K]
    {inp : HypInput} (r : Risch.JacK.KResult K inp) :
    r.fullCert.isSome ↔ ∃ r', r = .jac r' ∧ r'.fullCert.isSome := by
  cases r <;> simp [Risch.JacK.KResult.fullCert]

/-- **S-E7d (entry points: Hyp).** For any producers and in every realization, a complete
certificate of `rischHyp`'s answer has the source as its value. -/
theorem rischHyp_fullCert (prod : HypInput → Option HypCert) (inp : HypInput)
    (R : HypRealization inp C L) {f : HypFull inp} (hf : (rischHyp prod inp).fullCert = some f) :
    R.srcVal = HypFull.val R f :=
  HypResult.fullCert_val R _ (rischHyp_sound prod inp R) hf

/-- **S-E7d (HypB).** -/
theorem rischHypB_fullCert (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (inp : HypInput) (R : HypRealization inp C L)
    {f : HypBFull inp} (hf : (rischHypB prodA prodL inp).fullCert = some f) :
    R.srcVal = HypBFull.val R f :=
  HypBResult.fullCert_val R _ (rischHypB_sound prodA prodL inp R) hf

/-- **S-E7d (HypK).** -/
theorem rischHypK_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (inp : HypInput) (R : HypRealizationK K inp C L) {f : HypKFull K inp}
    (hf : (rischHypK prodA prodL prodK inp).fullCert = some f) : R.srcVal = HypKFull.val R f :=
  HypKResult.fullCert_val R _ (rischHypK_sound prodA prodL prodK inp R) hf

/-- **S-E7d (Tor).** -/
theorem rischTor_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (inp : HypInput) (R : HypRealizationK K inp C L)
    {f : HypKFull K inp} (hf : (Risch.Tor.rischTor prodA prodL prodK prodT inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f :=
  TorResult.fullCert_val R _ (Risch.Tor.rischTor_sound prodA prodL prodK prodT inp R) hf

section TypeZero'

variable {C₀ L₀ : Type} [Field C₀] [IsAlgClosed C₀] [CharZero C₀] [Field L₀] [Differential L₀]
  [Algebra C₀ L₀]

omit [IsAlgClosed C₀] in
/-- **S-E7b (Jac).** -/
theorem JacResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.Jac.JacResult K inp) (h : r.Holds R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | base r => exact TorResult.fullCert_val R r h hf
  | notElementaryJac c hc => simp [Risch.Jac.JacResult.fullCert] at hf
  | refused r whyJ => simp [Risch.Jac.JacResult.fullCert] at hf

omit [IsAlgClosed C₀] in
/-- **S-E7b (JacK).** -/
theorem KResult.fullCert_val {K : Type} [Field K] [DecidableEq K] [CharZero K] {inp : HypInput}
    (R : HypRealizationK K inp C₀ L₀) (r : Risch.JacK.KResult K inp) (h : r.Holds R)
    {f : HypKFull K inp} (hf : r.fullCert = some f) : R.srcVal = HypKFull.val R f := by
  cases r with
  | jac r => exact JacResult.fullCert_val R r h hf
  | notElementaryK c hc => simp [Risch.JacK.KResult.fullCert] at hf
  | refused r why => simp [Risch.JacK.KResult.fullCert] at hf

/-- **S-E7d (Jac).** -/
theorem rischJac_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (prodR : HypInput → Option Risch.Tor.TorCert)
    (b : Risch.Jac.SearchBounds) (inp : HypInput) (R : HypRealizationK K inp C₀ L₀)
    {f : HypKFull K inp}
    (hf : (Risch.Jac.rischJac prodA prodL prodK prodT prodR b inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f :=
  JacResult.fullCert_val R _ (Risch.Jac.rischJac_sound prodA prodL prodK prodT prodR b inp R) hf

/-- **S-E7d (JacK).** -/
theorem rischK_fullCert {K : Type} [Field K] [DecidableEq K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] (prodA : HypInput → Option HypCert)
    (prodL : HypInput → Option HypLogCert) (prodK : HypInput → Option (HypLogCertK K))
    (prodT : HypInput → Option Risch.Tor.TorCert) (prodR : HypInput → Option Risch.Tor.TorCert)
    (b : Risch.Jac.SearchBounds) (bK : Risch.JacK.KBounds) (inp : HypInput)
    (R : HypRealizationK K inp C₀ L₀) {f : HypKFull K inp}
    (hf : (Risch.JacK.rischK prodA prodL prodK prodT prodR b bK inp).fullCert = some f) :
    R.srcVal = HypKFull.val R f :=
  KResult.fullCert_val R _ (Risch.JacK.rischK_sound prodA prodL prodK prodT prodR b bK inp R) hf

end TypeZero'

/-! ## S-E5: W5 on the original curve, amended -/

/-- **S-E5 (W5 amended).** Hyp's normalized answer read on the original curve `y² = a`: the
antiderivative `∫A + ((h + b)/g)·y`. -/
theorem rischHyp_norm_origA {p : XYProblem} {nq : NormProblem} (hq : normXY p = some nq)
    (prod : HypInput → Option HypCert) (s s₀ : HypStored) (R : HypRealization (p.toHyp s₀) C L) :
    match rischHyp prod (nq.q.toHyp s) with
    | .integral c .. => p.src.f.hasGen = false ∧
        R.srcVal = certVal C R.ev (baseInt s.A) +
          (((R.ev c.h + R.ev c.lin.solVal) / R.ev nq.g) * R.y)′
    | .notElementary .. => p.src.f.hasGen = false ∧ ¬ HasElementaryIntegralAnyConstants L R.srcVal
    | .refused _ => True := by
  have h := rischHyp_norm_orig (C := C) hq prod s s₀ R
  rw [certVal_baseInt R.ev R.x_deriv R.const]
  exact h

end Risch.Hyp.EvenPart
