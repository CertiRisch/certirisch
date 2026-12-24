import Risch.Analytic.QI.ConicSound

/-!
# ADR 0076 §16's theorems, from §18: the case `q = 1 − u²`, `r = 1`

The checks and the transform are the same (`checkConic_eq`, `gOfC_eq`), and `ParamAt` gives `ConicAt` (`conicAt_of`). So §16's signed
statements about a general `u` (AS-S1′ to AS-S3) follow, word for word.
-/

set_option autoImplicit false
namespace Risch.Analytic.Conic
open Risch Risch.Printed Risch.Display Risch.Analytic Risch.Analytic.QI Risch.Analytic.ArcG0 Risch.Analytic.AC1 Risch.M2I Filter Topology

def rs1 (u : DExpr) : RootW := ⟨[(circ u, .rat 1)], [(u, .rat 1)], []⟩

theorem fwdC_eq (u : DExpr) (w : ParamW) (e : DExpr) : fwdC w (rs1 u) e = fwd u w e := by
  have f1 : ∀ a, findR (rs1 u).rad a = if sameV a (circ u) then some (circ u, .rat 1) else none := fun a => by
    simp only [findR, rs1, List.find?]; cases sameV a (circ u) <;> rfl
  have f2 : ∀ a, findR (rs1 u).arc a = if sameV a u then some (u, .rat 1) else none := fun a => by
    simp only [findR, rs1, List.find?]; cases sameV a u <;> rfl
  have f3 : rootS w (.rat 1) = w.Y := by simp [rootS, isOne]
  have f4 : ∀ raw, argT (rs1 u) raw = raw := fun _ => rfl
  induction e with
  | rpow a p ih =>
    simp only [fwdC, fwd, f1, ih]
    by_cases h1 : p.den = 2 <;> by_cases h2 : sameV a (circ u) = true <;> simp [h1, h2, f3]
  | arcsin a ih =>
    simp only [fwdC, fwd, f2, ih]
    by_cases h2 : sameV a u = true <;> simp [h2, f3, f4, Tof, uX]
  | arccos a ih =>
    simp only [fwdC, fwd, f2, ih]
    by_cases h2 : sameV a u = true <;> simp [h2, f3, f4, Tac]
  | _ => simp_all [fwdC, fwd]

theorem gOfC_eq (u : DExpr) (w : ParamW) (e : DExpr) : gOfC w (rs1 u) e = gOf u w e := by simp only [gOfC, gOf, fwdC_eq]

theorem one_eq : (RatFn.ofPoly (CompPoly.CPolynomial.C (1 : ℚ)) : RatFn ℚ) = 1 := by
  show RatFn.ofPoly _ = RatFn.ofPoly 1
  congr 1
  exact CompPoly.CPolynomial.C_one

theorem evalR_circ (v : RatFn ℚ) (u : DExpr) : evalR v 0 (circ u) = (evalR v 0 u).map fun a => 1 - a * a := by
  simp only [circ, evalR]; rw [one_eq]; cases evalR v 0 u <;> rfl

theorem checkConic_eq (u : DExpr) (w : ParamW) : checkConic (circ u) w = checkParam u w := by
  have h1 : checkCurveC (circ u) w = checkCurve u w := by
    unfold checkCurveC checkCurve
    rcases evalR sVar 0 w.X with _ | Xs
    · rfl
    rcases evalR sVar 0 w.Y with _ | Ys
    · rfl
    simp only [evalR_circ]; cases evalR Xs 0 u <;> rfl
  have h2 : checkRightC (circ u) w = checkRight u w := by
    unfold checkRightC checkRight
    rw [evalR_circ]; cases evalR sVar 0 u <;> rfl
  rw [checkConic, checkParam, h1, h2]

theorem circ_val (u : DExpr) (x : ℝ) : (circ u).val e0 x = 1 - u.val e0 x ^ 2 := by simp only [circ, DExpr.val]; push_cast; ring
theorem envQ_eq (u : DExpr) (x : ℝ) : envQ (circ u) x = envY u x := by funext i; simp only [envQ, envY, circ_val]
theorem sigC_eq (u : DExpr) (w : ParamW) (x : ℝ) : sigC (circ u) w x = sig u w x := by rw [sigC, envQ_eq, sig]

theorem conicAt_of {u : DExpr} {w : ParamW} {x : ℝ} (h : ParamAt u w x) : ConicAt (circ u) w (rs1 u) x := by
  obtain ⟨hu, hux, hS, hX, hY⟩ := h
  have hc : (circ u).DefinedAt e0 x := ⟨trivial, hu, hu⟩
  refine ⟨hc, by rw [circ_val]; have := abs_lt.1 hux; nlinarith, by rw [envQ_eq]; exact hS, by rw [sigC_eq]; exact hX,
    by rw [sigC_eq]; exact hY, ?_, fun t ht => by simp [rs1] at ht⟩
  intro p hp
  simp only [rs1, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ⟨hc, trivial, by simp [DExpr.val]⟩
  · exact ⟨hu, trivial, by simp [DExpr.val]⟩

theorem checkRoots_one {u : DExpr} (h : (evalR sVar 0 u).isSome) : checkRoots (circ u) (rs1 u) = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  have h0 : evalR sVar 0 (circ u) = some (1 - v * v) := by rw [evalR_circ, hv]; rfl
  have h1 : evalR sVar 0 (.mul (circ u) (.mul (.rat 1) (.rat 1))) = some ((1 - v * v) * (1 * 1)) := by
    simp only [evalR, h0, one_eq]; rfl
  have : sameV (circ u) (.mul (circ u) (.mul (.rat 1) (.rat 1))) = true := by
    simp only [sameV, h0, h1, eqR, decide_eq_true_eq, RatFn.equiv_iff, RatFn.toRatFunc_mul, RatFn.toRatFunc_one, mul_one]
  simp [checkRoots, rs1, this]

theorem evalR_some {u : DExpr} {w : ParamW} (hw : checkParam u w = true) : (evalR sVar 0 u).isSome := by
  simp only [checkParam, Bool.and_eq_true] at hw
  have h := hw.2; unfold checkRight at h
  cases h1 : evalR sVar 0 u with
  | none => rw [h1] at h; cases h
  | some _ => rfl

end Risch.Analytic.Conic

namespace Risch.Analytic.ArcG0
open Risch Risch.Printed Risch.Display Risch.Analytic Risch.Analytic.QI Risch.Analytic.AC1 Risch.Analytic.Conic Risch.M2I Filter Topology

/-- **AS-S1′ (approved by the lead, 2026-12-23).** -/
theorem compose_sound (u : DExpr) (w : ParamW) (hw : checkParam u w = true) (f g : ℝ → ℝ) (G σ : ℝ → ℝ)
    (hσ : ∀ x, σ x = (w.S).val (envY u x) x) (x : ℝ) (hu : u.DefinedAt (fun _ => 0) x)
    (hux : |u.val (fun _ => 0) x| < 1) (hS : (w.S).DefinedAt (envY u x) x) (hX : (w.X).DefinedAt (fun _ => 0) (σ x))
    (hg : g (σ x) = f ((w.X).val (fun _ => 0) (σ x)) * deriv (fun s => (w.X).val (fun _ => 0) s) (σ x))
    (hG : HasDerivAt G (g (σ x)) (σ x)) : HasDerivAt (G ∘ σ) (f x) x := by
  obtain rfl : σ = sigC (circ u) w := funext fun t => by rw [hσ, sigC, envQ_eq]
  exact conic_compose (by rw [checkConic_eq]; exact hw) f g G x ⟨trivial, hu, hu⟩
    (by rw [circ_val]; have := abs_lt.1 hux; nlinarith) (by rw [envQ_eq]; exact hS) hX hg hG

/-- **AS-S3 (the printed form).** `P` is the formula printed, in `x`, from any producer. If `checkQ` accepts `P`
transformed to `s` against the integrand transformed to `s`, then `P` itself is an antiderivative of the integrand `e`
at every `x` where the parametrization is usable, `P` and `e` are defined, and `σ x` is reachable from the anchor. -/
theorem arc_printed {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e P : DExpr} (he : Plain e = true)
    (hP : Plain P = true) {q : CheckQW} (h : checkQ ⟨fwd u w P, []⟩ (gOf u w e) q = true) {x : ℝ} (hx : ParamAt u w x)
    (hed : e.DefinedAt e0 x) (hPd : P.DefinedAt e0 x)
    (hseg : SegOK q.c (sig u w x) (diffQ ⟨fwd u w P, []⟩ (gOf u w e) q.intFirst)) :
    HasDerivAt (fun t => P.val e0 t) (e.val e0 x) x := by
  have key := conic_printed (q := circ u) (rs := rs1 u) (by rw [checkConic_eq]; exact hw) (checkRoots_one (evalR_some hw)) he hP
    (by rw [fwdC_eq, gOfC_eq]; exact h) (conicAt_of hx) hed hPd (by rw [fwdC_eq, gOfC_eq, sigC_eq]; exact hseg)
  exact key

/-- **AS-S3 on a set**, in Q3b-S's shape. -/
theorem arc_printed_on {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e P : DExpr} (he : Plain e = true)
    (hP : Plain P = true) {q : CheckQW} (h : checkQ ⟨fwd u w P, []⟩ (gOf u w e) q = true) {I : Set ℝ}
    (hI : ∀ x ∈ I, ParamAt u w x ∧ e.DefinedAt e0 x ∧ P.DefinedAt e0 x ∧
      SegOK q.c (sig u w x) (diffQ ⟨fwd u w P, []⟩ (gOf u w e) q.intFirst)) :
    (⟨P, []⟩ : DForm).AntiderivOn e0 (fun t => e.val e0 t) I := by
  refine conic_printed_on (q := circ u) (w := w) (rs := rs1 u) (cq := q) (by rw [checkConic_eq]; exact hw)
    (checkRoots_one (evalR_some hw)) he hP (by rw [fwdC_eq, gOfC_eq]; exact h) fun x hx => ?_
  obtain ⟨a, b, c, d⟩ := hI x hx
  exact ⟨conicAt_of a, b, c, by rw [fwdC_eq, gOfC_eq, sigC_eq]; exact d⟩

/-- **AS-S2 at a point.** No `F` with an elementary germ at `x` has `F′ = e` at the real points near `x`. -/
theorem arc_notElementary_near {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e : DExpr} (he : Plain e = true)
    (pr : ExprK KI → RebaseW KI) (c : ℚ) (hc : AdmQAt c (gOf u w e) = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr (gOf u w e) = .ran k' rc o h .notElementary) {x : ℝ}
    (hx : ParamAt u w x) (hed : e.DefinedAt e0 x) (hseg : SegOK c (sig u w x) (gOf u w e)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn {x} F ∧ ∀ᶠ t : ℝ in 𝓝 x, deriv F t = (e.val e0 t : ℂ) := by
  rw [← gOfC_eq] at hc hr hseg
  exact conic_notElementary_on (q := circ u) (by rw [checkConic_eq]; exact hw) (checkRoots_one (evalR_some hw)) he pr c hc k' rc o h hr
    rfl (conicAt_of hx) hed (by rw [sigC_eq]; exact hseg)

/-- **AS-S2 (notElementary).** If the run answers `notElementary` on the integrand transformed to `s`, then on any real
set `J` containing a point `x` where the parametrization is usable, `e` is defined and `σ x` is reachable from the
anchor, no function elementary on `J` has the integrand (`f`: any analytic function agreeing with `e` near `x`) as its
derivative on `J`.

**What "on `J`" means.** At *each* point `t` of `J`, a neighbourhood is meant, not the point alone: `F` is analytic at `t`
with an elementary germ there, and `F′ = f` on a complex neighbourhood of `t`. So `J = {x}` says "no elementary
antiderivative near `x`", the strongest case: every larger `J` follows from it. (Asking for `F′ = f` at the single point
`x` would exclude nothing: `F(z) = f(x)·z` has it.) `arc_notElementary_near` is the case `{x}`, with `F′ = e` asked only
at the real points near `x`. -/
theorem arc_notElementary_on {u : DExpr} {w : ParamW} (hw : checkParam u w = true) {e : DExpr} (he : Plain e = true)
    (pr : ExprK KI → RebaseW KI) (c : ℚ) (hc : AdmQAt c (gOf u w e) = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr (gOf u w e) = .ran k' rc o h .notElementary) {J : Set ℝ} {x : ℝ} (hxJ : x ∈ J)
    (hx : ParamAt u w x) (hed : e.DefinedAt e0 x) (hseg : SegOK c (sig u w x) (gOf u w e))
    (f : ℂ → ℂ) (hf : AnalyticAt ℂ f x) (hfe : ∀ᶠ t : ℝ in 𝓝 x, f t = (e.val e0 t : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z := by
  rintro ⟨F, hE, hd⟩
  refine arc_notElementary_near hw he pr c hc k' rc o h hr hx hed hseg ⟨F, fun s h => ?_, ?_⟩
  · obtain rfl : s = x := h
    exact hE _ hxJ
  · filter_upwards [hfe, Complex.continuous_ofReal.continuousAt.eventually (hd x hxJ)] with t h1 h2
    rw [h2, h1]

end Risch.Analytic.ArcG0
