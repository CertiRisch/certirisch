import Risch.Analytic.QI.ArcSound

/-!
# ADR 0076 §16: arcsin(αx + β) and arccos(αx + β) on the whole interval |αx + β| < 1

`segAll`: every trigonometric argument of the integrand in `s` is defined at every `s`, so every point of the interval is
reachable from the anchor. The tool's interval sentence rests on `affine_printed_on` and `affine_notElementary_on`.
-/

set_option autoImplicit false
namespace Risch.Analytic.ArcG0
open Risch Risch.Printed Risch.Display Risch.Analytic Risch.Analytic.QI Risch.Analytic.AC1 Risch.M2I Filter Topology

/-! ## Arguments defined at every `s` -/

/-- `p = k·(1 + s²)ʲ`, `k ≠ 0`: no real root. -/
def noRoot (p : Poly ℚ) : Bool :=
  p.leadingCoeff != 0 && p == CompPoly.CPolynomial.C p.leadingCoeff *
    (1 + CompPoly.CPolynomial.X * CompPoly.CPolynomial.X) ^ (p.natDegree / 2)

/-- A rational expression with no zero, by its numerator in `ℚ(s)`. -/
def nz (a : DExpr) : Bool := match evalR sVar 0 a with | some v => noRoot v.num | none => false

/-- Defined at every real `s`, by syntax: every divisor's numerator is `k·(1 + s²)ʲ`. -/
def defAll : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => defAll a && defAll b
  | .neg a | .exp a | .sin a | .cos a | .arctan a => defAll a
  | .inv a => defAll a && nz a
  | .zpow a k => defAll a && (decide (0 ≤ k) || nz a)
  | _ => false

/-- **AS-D4 `segAll`:** in the fragment, and every trigonometric and arctan argument defined at every `s`. This is
reachability (`SegOK`), not definedness: divisors, logarithms and `exp`'s argument outside those are not looked at. -/
def segAll (e : DExpr) : Bool := InQI e && (segArgs e).all defAll

theorem noRoot_ne {p : Poly ℚ} (h : noRoot p = true) (t : ℝ) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) t p.toPoly ≠ 0 := by
  simp only [noRoot, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  have hl := h.1
  rw [h.2]
  have e : (CompPoly.CPolynomial.C p.leadingCoeff *
      (1 + CompPoly.CPolynomial.X * CompPoly.CPolynomial.X) ^ (p.natDegree / 2) : Poly ℚ).toPoly =
      Polynomial.C p.leadingCoeff * (1 + Polynomial.X * Polynomial.X) ^ (p.natDegree / 2) := by
    simp [CompPoly.CPolynomial.toPoly_mul, CompPoly.CPolynomial.toPoly_pow, CompPoly.CPolynomial.toPoly_add,
      CompPoly.CPolynomial.C_toPoly, CompPoly.CPolynomial.X_toPoly, CompPoly.CPolynomial.toPoly_one]
  rw [e, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul, Polynomial.eval₂_X]
  exact mul_ne_zero (by simpa using hl) (pow_ne_zero _ (by nlinarith [mul_self_nonneg t]))

theorem nz_ne {a : DExpr} (h : nz a = true) {t : ℝ} (hd : a.DefinedAt e0 t) : a.val e0 t ≠ 0 := by
  unfold nz at h
  split at h
  swap
  · simp at h
  rename_i v hv
  have hc := (rat_cont (ratY_evalR a v hv) hd).continuousAt
  have k : ∀ᶠ s in 𝓝[≠] t, a.val e0 s = ev s v.toRatFunc :=
    evalR_val (env := fun _ _ => 0) (Eventually.of_forall fun t => (ev_X t).symm)
      (Eventually.of_forall fun t => by simp [ev_zero]) a v hv
  have key : ∀ᶠ s in 𝓝[≠] t, a.val e0 s * Polynomial.eval₂ (algebraMap ℚ ℝ) s v.den.toPoly =
      Polynomial.eval₂ (algebraMap ℚ ℝ) s v.num.toPoly := by
    filter_upwards [k, ev_mul v.toRatFunc (algebraMap (Polynomial ℚ) (RatFunc ℚ) v.den.toPoly) t] with s h1 h2
    rw [RatFn.toRatFunc_def, div_mul_cancel₀ _ (RatFn.ι_ne_zero v.den_ne_zero)] at h2
    simp only [ev, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply] at h2
    rw [h1, h2, ev, RatFn.toRatFunc_def]
  have hp : ∀ p : Polynomial ℚ, ContinuousAt (fun s : ℝ => Polynomial.eval₂ (algebraMap ℚ ℝ) s p) t := fun p => by
    simp only [← Polynomial.eval_map]; exact (p.map (algebraMap ℚ ℝ)).continuous.continuousAt
  have h3 := tendsto_nhds_unique (l := 𝓝[≠] t) (((hc.mul (hp v.den.toPoly)).tendsto.mono_left nhdsWithin_le_nhds).congr' key)
    ((hp v.num.toPoly).tendsto.mono_left nhdsWithin_le_nhds)
  intro h0
  exact noRoot_ne h t (by rw [← h3]; simp only [Pi.mul_apply, h0, zero_mul])

theorem defAll_sound (t : ℝ) : ∀ e : DExpr, defAll e = true → e.DefinedAt e0 t := by
  intro e
  induction e with
  | x | rat _ => intro _; trivial
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [defAll, Bool.and_eq_true] at h; exact ⟨iha h.1, ihb h.2⟩
  | neg a iha | exp a iha | sin a iha | cos a iha | arctan a iha => intro h; exact iha h
  | inv a iha => intro h; simp only [defAll, Bool.and_eq_true] at h; exact ⟨iha h.1, nz_ne h.2 (iha h.1)⟩
  | zpow a k iha =>
    intro h; simp only [defAll, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    exact ⟨iha h.1, h.2.imp id fun h2 => nz_ne h2 (iha h.1)⟩
  | _ => intro h; simp [defAll] at h

theorem segAll_sound {e : DExpr} (h : segAll e = true) (c : ℚ) (s : ℝ) : SegOK c s e := by
  simp only [segAll, Bool.and_eq_true, List.all_eq_true] at h
  exact fun a ha t _ => defAll_sound t a (h.2 a ha)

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
