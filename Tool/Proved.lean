import Risch.Display.Tower
import Risch.Display.Curve
import Risch.Display.AtomsSound
import Risch.Display.FloorLine
import Risch.Analytic.QI.SegCheck
import Risch.Sturm.Isolate

/-!
# ADR 0077 B2: the bundled display checks

The tool says a formula is "proved as printed" only through one of the checks here. Each one runs a display checker
**together with every condition its theorem needs beyond the display's and the integrand's own definedness**, so a
claim cannot forget one (the lead, 2026-12-23, after `checkQ` was called without `SegOK`). Each has a soundness
theorem whose only remaining hypotheses are the ones the claim's sentence names: the set (an interval, or a branch of
the curve) and that the formula shown and the integrand are defined there.

* `byT`: `checkT` (its theorem has no further condition).
* `byQ`: `checkQ` and `segCheck` on the same interval (`checkQ_antiderivOn`'s `SegOK`).
* `byC`: `checkC` and, at every real point, the nonvanishing of the witness denominators, the curve's coefficient
  denominators and the leading coefficient (`checkC_antiderivAlongY`'s `condsC`), by `nzAll` (Sturm, proved).
* `byA`: `checkA` (ADR 0078) on evidence found by `Tool/AtomsProd.lean`; it checks every condition itself, and that the
  formula and the integrand are both defined around the evidence's point.
* `byF`: `checkFloor` (ADR 0078 §18), for a formula with `⌊·⌋` on the whole line: `checkA` on the part without `⌊·⌋` and on
  the size of its jumps, and the integrand's definedness at every real point.

`Test/ProvedBundles.lean` fails if another file under `Tool/` calls a bare checker.
-/

/-- What a producer gives to `checkA`: atoms, factors, certificate, point, parameter values. All witnesses. -/
structure Risch.Display.Atoms.Evidence where
  A : List Risch.Printed.DExpr
  B : List (Risch.Display.Atoms.Pol A.length)
  c : Risch.Display.Atoms.Cert A.length
  x₀ : ℚ
  pv : List ℚ

/-- What a producer gives to `checkFloor`: the formula in `x = tan(qx/2)`, the period, `q`, and evidence for the two
derivatives. All witnesses. -/
structure Risch.Display.Atoms.FloorEvidence where
  S : Risch.Printed.DExpr
  P : Risch.Printed.DExpr
  q : ℚ
  main : Risch.Display.Atoms.Evidence
  jump : Risch.Display.Atoms.Evidence

namespace Risch.Tool.Proved

open Risch Risch.Printed Risch.Display Risch.Display.Curve

/-- **`checkT`, bundled.** `checkT_antiderivOn` needs only the display's and the integrand's conditions. -/
def byT (d : DForm) (f : DExpr) : Bool := checkT d f

theorem byT_sound (env : ℕ → ℝ) {d : DForm} {f : DExpr} (h : byT d f = true) {I : Set ℝ}
    (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond f)) :
    d.AntiderivOn env (fun t => f.val env t) I :=
  checkT_antiderivOn env h hI

/-- **`checkQ`, bundled with `SegOK`** on the open interval `(lo, hi)` (`none`: unbounded), by `segCheck` at the
witness's anchor `w.c`. -/
def byQ (d : DForm) (f : DExpr) (w : CheckQW) (lo hi : Option ℚ) : Bool :=
  checkQ d f w && Risch.Analytic.QI.segCheck w.c lo hi (diffQ d f w.intFirst)

theorem byQ_sound (env : ℕ → ℝ) {d : DForm} {f : DExpr} {w : CheckQW} {lo hi : Option ℚ}
    (h : byQ d f w lo hi = true) {I : Set ℝ}
    (hI : ∀ t ∈ I, Risch.Analytic.QI.InIv lo hi t ∧ CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond f)) :
    d.AntiderivOn env (fun t => f.val env t) I := by
  simp only [byQ, Bool.and_eq_true] at h
  exact checkQ_antiderivOn env h.1 fun t ht =>
    ⟨(hI t ht).2.1, (hI t ht).2.2, Risch.Analytic.QI.segCheck_sound h.2 (hI t ht).1⟩

/-- **`checkA`, bundled** with its evidence. -/
def byA (d : DForm) (f : DExpr) (e : Atoms.Evidence) : Bool := Atoms.checkA e.A e.B d f e.c e.x₀ e.pv

/-- For all values of the parameters, wherever both are defined; and both are defined near the point, for the evidence's
parameter values. -/
theorem byA_sound {d : DForm} {f : DExpr} {e : Atoms.Evidence} (h : byA d f e = true) :
    (∀ (env : ℕ → ℝ) (t : ℝ), d.main.DefinedAt env t → f.DefinedAt env t →
      HasDerivAt (fun s => d.main.val env s) (f.val env t) t) ∧
    ∀ᶠ t in nhds (e.x₀ : ℝ), d.main.DefinedAt (Atoms.penv e.pv) t ∧ f.DefinedAt (Atoms.penv e.pv) t :=
  Atoms.checkA_sound h

/-- **`checkFloor`, bundled** with its evidence: a shown formula with `⌊·⌋`, on the whole line. -/
def byF (a f : DExpr) (e : Atoms.FloorEvidence) : Bool :=
  Atoms.checkFloor a f e.S e.P e.q e.main.A e.main.B e.main.c e.main.x₀ e.main.pv
    e.jump.A e.jump.B e.jump.c e.jump.x₀ e.jump.pv

/-- The integrand is defined at every real point, and the shown formula, with limits filled in where it is undefined, is
an antiderivative of it on the whole line. -/
theorem byF_sound {a f : DExpr} {e : Atoms.FloorEvidence} (h : byF a f e = true) (env : ℕ → ℝ) :
    (∀ t, f.DefinedAt env t) ∧ Atoms.AntiderivLim env a (fun t => f.val env t) Set.univ :=
  Atoms.checkFloor_sound h env

/-- A polynomial over ℚ with no real zero: nonzero, and Sturm isolation finds no root (`isolate_length`). -/
def nzAll (p : Poly ℚ) : Bool := p != 0 && (Risch.Sturm.isolate p).isEmpty

theorem nzAll_sound {p : Poly ℚ} (h : nzAll p = true) (t : ℝ) :
    (p : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t ≠ 0 := by
  simp only [nzAll, Bool.and_eq_true, bne_iff_ne, ne_eq, List.isEmpty_iff] at h
  obtain ⟨hp, hi⟩ := h
  have hR : Risch.Sturm.toR p ≠ 0 := fun h0 => hp ((Risch.Sturm.toR_eq_zero_iff p).mp h0)
  have hc := Risch.Sturm.isolate_length hp
  rw [hi, List.length_nil] at hc
  intro h0
  have hroot : t ∈ (Risch.Sturm.toR p).roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hR, Polynomial.IsRoot.def, Risch.Sturm.toR,
      Polynomial.eval_map]
    exact h0
  have := Finset.card_pos.mpr ⟨t, hroot⟩
  omega

/-- The denominators `condsC` asks to be nonzero, besides the display's and the integrand's conditions. -/
def condPolys (C : CurveC) (W : RElt) (wit : List RElt) : List (Poly ℚ) :=
  (W :: wit).flatMap (fun v => v.map fun c => (show Frac ℚ from c).1.den) ++
    C.F.map (fun c => (show Frac ℚ from c).1.den) ++ [(show Frac ℚ from C.lead⁻¹).1.den]

/-- **`checkC`, bundled**: the curve checker, and every denominator of `condsC` nonzero at every real point. -/
def byC (d : DForm) (f : DExpr) (C : CurveC) (W : RElt) (wit : List RElt) : Bool :=
  checkC d f C W wit && (condPolys C W wit).all nzAll

theorem byC_sound (env : ℕ → ℝ) {d : DForm} {f : DExpr} {C : CurveC} {W : RElt} {wit : List RElt}
    (h : byC d f C W wit = true) {I : Set ℝ} {yb : ℝ → ℝ} (hb : IsBranch C I yb)
    (hI : ∀ t ∈ I, (∀ c ∈ defCondY d.main, Cond.HoldsY env yb t c) ∧ (∀ c ∈ defCondY f, Cond.HoldsY env yb t c)) :
    d.AntiderivAlongY env f I yb := by
  simp only [byC, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hc, hn⟩ := h
  refine checkC_antiderivAlongY env hc hb fun t ht c hc' => ?_
  simp only [condsC, witConds, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton] at hc'
  rcases hc' with (((h1 | h2) | ⟨v, hv, x, hx, rfl⟩) | ⟨x, hx, rfl⟩) | rfl
  · exact (hI t ht).1 c h1
  · exact (hI t ht).2 c h2
  · exact nzAll_sound (hn _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
      (List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨x, hx, rfl⟩⟩)))))) t
  · exact nzAll_sound (hn _ (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨x, hx, rfl⟩)))))) t
  · exact nzAll_sound (hn _ (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))) t

end Risch.Tool.Proved
