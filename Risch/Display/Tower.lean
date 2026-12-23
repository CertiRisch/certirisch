import Risch.Display.Core
import Risch.Analytic.QI.Adm
import Risch.BuildK.Check

/-!
# ADR 0076 Q3b: the display check on the built towers (`checkQ`)

ADR 0074's `checkT` encodes a display only in `ℚ(i)(E)`, `E = e^{iqx}`: no `x` outside trig, no exp or log. Every
answer of the ℚ(i) route in the tool has one of these, so none can pass `checkT`. `checkQ` is a sibling checker (`checkT`
and its signed statements are unchanged): it lowers `derivD(display) − integrand` with QI-D2's `lowerQ`, and accepts
when a checked tower representation of it (ADR 0018's `repOfK`, its certificate a witness) has value `0`, the
difference being admissible (QI-D8's `AdmQ`).

Signed off 2026-12-22 (ADR 0076 §11). Proof of Q3b-S: `conds_defined`/`derivD_conds` (ADR 0074) give `DefinedAt` of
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

/-- **Q3b-W (amended, ADR 0076 §15).** The witness: the order, the builder's certificate for the difference in that
order, and the anchor `c` (`0`: option (a)'s check). -/
structure CheckQW where
  intFirst : Bool
  rc : RepCertK
  c : ℚ := 0

/-- **Q3b-D2 (amended, ADR 0076 §15).** The tower check: no root sums, the difference admissible at the witness's
anchor (`AdmQAt w.c`), its lowering over `ℚ(i)` exists, and the witness's certificate represents it (`repOfK`) with
value `0`. -/
def checkQ (d : DForm) (fD : DExpr) (w : CheckQW) : Bool :=
  d.sums.isEmpty && AdmQAt w.c (diffQ d fD w.intFirst) &&
    match lowerQ ιI (diffQ d fD w.intFirst) with
    | none => false
    | some k =>
      match repOfK k w.rc with
      | .ok o => decide (o.top = 0)
      | .error _ => false

/-! ## Helpers: an `InQI` expression reads no parameter -/

theorem admQ_inQI : ∀ a : DExpr, AdmQ a = true → InQI a = true := by
  intro a; induction a <;> simp_all [AdmQ, InQI]

theorem admQAt_inQI (c : ℚ) : ∀ a : DExpr, AdmQAt c a = true → InQI a = true := by
  intro a; induction a <;> simp_all [AdmQAt, InQI]

theorem val_env (env : ℕ → ℝ) (t : ℝ) : ∀ a : DExpr, InQI a = true → a.val env t = a.val (fun _ => 0) t := by
  intro a; induction a <;> simp_all [InQI, DExpr.val]

theorem defAt_env (env : ℕ → ℝ) (t : ℝ) : ∀ a : DExpr, InQI a = true →
    (a.DefinedAt env t ↔ a.DefinedAt (fun _ => 0) t) := by
  intro a; induction a <;> simp_all [InQI, DExpr.DefinedAt, val_env]

open Risch.Analytic Risch.Analytic.A6b Topology in
/-- **Q3b-S (amended, ADR 0076 §15).** A display `checkQ` accepts (for any witness `w`) is an antiderivative of the
integrand at every point where the display's and the integrand's conditions (`defCond`) hold and which is reachable
from the witness's anchor (`SegOK`; at `w.c = 0` on an `AdmQ` difference every point is, `segOK_of_admQ`): ADR 0074
D-S3T's reading. -/
theorem checkQ_antiderivOn (env : ℕ → ℝ) {d : DForm} {fD : DExpr} {w : CheckQW} (h : checkQ d fD w = true)
    {I : Set ℝ} (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD) ∧
      SegOK w.c t (diffQ d fD w.intFirst)) :
    d.AntiderivOn env (fun t => fD.val env t) I := by
  obtain ⟨m, ss⟩ := d
  simp only [checkQ, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨hs, hadm⟩, h2⟩ := h
  subst hs
  split at h2
  · exact absurd h2 (by simp)
  rename_i k hk
  split at h2
  swap
  · exact absurd h2 (by simp)
  rename_i o ho
  have h0 : o.top = 0 := by simpa using h2
  refine ⟨fun s hs => by simp at hs, fun t => m.val env t, ⟨fun _ _ _ => 0, fun j => j.elim0, fun t _ => by simp⟩,
    fun t ht => ⟨conds_defined env t m (hI t ht).1, ?_⟩⟩
  have hd := derivD_hasDerivAt' env t m (hI t ht).1
  suffices hv : (derivD m).val env t = fD.val env t by rwa [hv] at hd
  set g := diffQ ⟨m, []⟩ fD w.intFirst with hg
  have hin := admQAt_inQI w.c g hadm
  have hdm := conds_defined env t _ (derivD_conds env t m (hI t ht).1)
  have hdf := conds_defined env t fD (hI t ht).2.1
  have hdef : g.DefinedAt (fun _ => 0) t := by
    rw [← defAt_env env t g hin]
    cases hb : w.intFirst <;> simp [hg, diffQ, hb, DExpr.DefinedAt, hdm, hdf]
  obtain ⟨κ⟩ := emb_nonempty
  have hκ : κ ιI * κ ιI = -1 := by rw [← map_mul, ιI_mul_ιI, map_neg, map_one]
  have hkh := khyps_of_good κ w.c t k (lower_good κ ιI hκ w.c t g k hk hadm (hI t ht).2.2 hdef)
  obtain ⟨hdef', hF, hev⟩ := kbridgeκ κ t (LprinK κ) (acDomAt w.c t) k hkh
  obtain ⟨-, -, hsound⟩ := repOfK_sound (L := M (t : ℂ)) k w.rc o ho
  obtain ⟨φ, -, htop⟩ := hsound ((algebraMap ℂ (M (t : ℂ))).comp κ) (acDomAt w.c t).toExpLog (X (t : ℂ)) (X_deriv _) hdef'
  rw [h0, map_zero, hev] at htop
  have hz : ∀ᶠ z in 𝓝 (t : ℂ), cvalκ κ (LprinK κ) k z = (fun _ => (0 : ℂ)) z :=
    eq_nhds_of_mk hF analyticAt_const htop.symm
  obtain ⟨-, eP⟩ := lowerQ_real κ ιI hκ g k hk t hdef
  have z1 : cvalP κ k (t : ℂ) = 0 := by
    have := hz.self_of_nhds; rw [cvalκ_LprinK] at this; simpa using this
  have z2 := eP.self_of_nhds
  have hg0 : g.val (fun _ => 0) t = 0 := by exact_mod_cast z2.symm.trans z1
  rw [← val_env env t g hin] at hg0
  cases hb : w.intFirst <;> simp [hg, diffQ, hb, DExpr.val] at hg0 <;> linarith

end Risch.Display
