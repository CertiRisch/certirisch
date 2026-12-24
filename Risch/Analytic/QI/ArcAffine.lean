import Risch.Analytic.QI.ArcConic
import Risch.Analytic.QI.DefinedAll

/-!
# ADR 0076 §16: arcsin(αx + β) and arccos(αx + β) on the whole interval |αx + β| < 1

`segAll`: every trigonometric argument of the integrand in `s` is defined at every `s`, so every point of the interval is
reachable from the anchor. The tool's interval sentence rests on `affine_printed_on` and `affine_notElementary_on`.
-/

set_option autoImplicit false
namespace Risch.Analytic.ArcG0
open Risch Risch.Printed Risch.Display Risch.Analytic Risch.Analytic.QI Risch.Analytic.AC1 Risch.M2I Filter Topology

/-! ## Arguments defined at every `s` -/

/-- **AS-D4 `segAll`:** in the fragment, and every trigonometric and arctan argument defined at every `s`. This is
reachability (`SegOK`), not definedness: divisors, logarithms and `exp`'s argument outside those are not looked at. -/
def segAll (e : DExpr) : Bool := InQI e && (segArgs e).all definedEverywhere

theorem segAll_sound {e : DExpr} (h : segAll e = true) (c : ℚ) (s : ℝ) : SegOK c s e := by
  simp only [segAll, Bool.and_eq_true, List.all_eq_true] at h
  exact fun a ha t _ => conds_defined e0 t a (definedEverywhere_sound e0 t (h.2 a ha))

/-! ## `u = α·x + β` -/

def uAff (α β : ℚ) : DExpr := .add (.mul (.rat α) .x) (.rat β)
def den1 : DExpr := .inv (.add (.rat 1) (.zpow .x 2))
/-- `2s/(1 + s²)` and `(1 − s²)/(1 + s²)`. -/
def sn : DExpr := .mul (.mul (.rat 2) .x) den1
def cs : DExpr := .mul (.add (.rat 1) (.neg (.zpow .x 2))) den1
def xAff (α β : ℚ) (v : DExpr) : DExpr := .mul (.rat α⁻¹) (.add v (.rat (-β)))
/-- The witness for arcsin (`u = 2s/(1 + s²)`, `T(s) = s`), and for arccos (`u = (1 − s²)/(1 + s²)`, `T(s) = s`). -/
def wAff (α β : ℚ) (cos : Bool) : ParamW :=
  if cos then ⟨xAff α β cs, sn, .mul (.param 0) (.inv (.add (.rat 1) (uAff α β)))⟩
  else ⟨xAff α β sn, cs, .mul (uAff α β) (.inv (.add (.rat 1) (.param 0)))⟩

theorem uAff_val (α β : ℚ) (x : ℝ) : (uAff α β).val e0 x = α * x + β := by simp [uAff, DExpr.val]

/-- The witness is usable wherever `|αx + β| < 1`. -/
theorem wAff_usable (α β : ℚ) (cos : Bool) {x : ℝ} (hx : |(α : ℝ) * x + β| < 1) : ParamAt (uAff α β) (wAff α β cos) x := by
  have hd : ∀ s : ℝ, den1.DefinedAt e0 s := fun s => by
    refine ⟨⟨trivial, trivial, .inl (by norm_num)⟩, ?_⟩
    simp only [DExpr.val]; push_cast; exact (by positivity : (0 : ℝ) < 1 + s ^ (2 : ℤ)).ne'
  have hs : ∀ s : ℝ, sn.DefinedAt e0 s := fun s => ⟨⟨trivial, trivial⟩, hd s⟩
  have hc : ∀ s : ℝ, cs.DefinedAt e0 s := fun s => ⟨⟨trivial, trivial, .inl (by norm_num)⟩, hd s⟩
  refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, by rw [uAff_val]; exact hx, ?_, ?_, ?_⟩
  · cases cos
    · refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
      simp only [DExpr.val, envY, ite_true]; push_cast; positivity
    · refine ⟨trivial, ⟨trivial, ⟨trivial, trivial⟩, trivial⟩, ?_⟩
      have h : (uAff α β).val (envY (uAff α β) x) x = α * x + β := by simp [uAff, DExpr.val]
      simp only [DExpr.val]; rw [h]; have := (abs_lt.1 hx).1; push_cast; linarith
  · cases cos
    · exact ⟨trivial, hs _, trivial⟩
    · exact ⟨trivial, hc _, trivial⟩
  · cases cos
    · exact hc _
    · exact hs _

/-- **AS-D5 `checkArc`:** everything the printed formula's claim rests on, in one check (`checkQ` alone accepts false
formulas: `Test/Adr76Arcsin.lean`, the review's F1 and F2). -/
def checkArc (α β : ℚ) (cos : Bool) (e P : DExpr) (q : CheckQW) : Bool :=
  checkParam (uAff α β) (wAff α β cos) && Plain e && Plain P &&
    checkQ ⟨fwd (uAff α β) (wAff α β cos) P, []⟩ (gOf (uAff α β) (wAff α β cos) e) q &&
    segAll (diffQ ⟨fwd (uAff α β) (wAff α β cos) P, []⟩ (gOf (uAff α β) (wAff α β cos) e) q.intFirst)

/-- **AS-D6 `checkArcNE`:** what the notElementary claim rests on besides the run's answer; `c` is the anchor. -/
def checkArcNE (α β : ℚ) (cos : Bool) (e : DExpr) (c : ℚ) : Bool :=
  checkParam (uAff α β) (wAff α β cos) && Plain e && AdmQAt c (gOf (uAff α β) (wAff α β cos) e) &&
    segAll (gOf (uAff α β) (wAff α β cos) e)

/-- **AS-S3 for `u = αx + β`:** the printed formula `P` has the integrand as its derivative at every `x` with
`|αx + β| < 1` where both are defined. The set need not be an interval: `P` can be undefined at a point where the integrand
is not (`arctan(1/x)` at 0), and its constant can then differ between the two sides; it can also be empty. So the claim
is made on each open interval where both are defined. -/
theorem affine_printed_on {α β : ℚ} {cos : Bool} {e P : DExpr} {q : CheckQW} (h : checkArc α β cos e P q = true) :
    (⟨P, []⟩ : DForm).AntiderivOn e0 (fun t => e.val e0 t)
      {x | |(α : ℝ) * x + β| < 1 ∧ e.DefinedAt e0 x ∧ P.DefinedAt e0 x} := by
  simp only [checkArc, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hw, he⟩, hP⟩, h⟩, hs⟩ := h
  exact arc_printed_on hw he hP h fun _ hx => ⟨wAff_usable α β cos hx.1, hx.2.1, hx.2.2, segAll_sound hs _ _⟩

/-- **AS-S2 for `u = αx + β`:** let `J` be any real set containing a point `x` with `|αx + β| < 1` where the integrand is
defined. No function elementary on `J` has the integrand as its derivative at the real points near `x`. The strongest case is
`J = {x}` ("near `x`"); nothing is said about points where the integrand is undefined. -/
theorem affine_notElementary_on {α β : ℚ} {cos : Bool} {e : DExpr} {c : ℚ} (hc : checkArcNE α β cos e c = true)
    (pr : ExprK KI → RebaseW KI) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr (gOf (uAff α β) (wAff α β cos) e) = .ran k' rc o h .notElementary) {J : Set ℝ} {x : ℝ}
    (hxJ : x ∈ J) (hx : |(α : ℝ) * x + β| < 1) (hed : e.DefinedAt e0 x) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ᶠ t : ℝ in 𝓝 x, deriv F t = (e.val e0 t : ℂ) := by
  simp only [checkArcNE, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hw, he⟩, ha⟩, hs⟩ := hc
  rintro ⟨F, hE, hd⟩
  exact arc_notElementary_near hw he pr c ha k' rc o h hr (wAff_usable α β cos hx) hed (segAll_sound hs _ _)
    ⟨F, fun s h => by obtain rfl : s = x := h; exact hE _ hxJ, hd⟩

end Risch.Analytic.ArcG0
