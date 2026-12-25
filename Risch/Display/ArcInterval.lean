import Risch.Display.FloorLine
import Risch.Analytic.QI.ArcAffine
import Risch.Analytic.QI.SegCheck

/-!
# arcsin(αx + β), arccos(αx + β): the printed interval, checked (ADR 0078 §22)

`arcEnds` decides that `|αx + β| < 1` on all of an open interval `(p, q)`, `defIv` that a formula is defined at every point
of it (zeros by root isolation, `isolateIcc_spec`, exactly). How the ends were computed does not matter.
-/

set_option autoImplicit false
namespace Risch.Display.Atoms
open Risch Risch.Printed Risch.Display Risch.Analytic.ArcG0 Risch.Analytic.QI CPoly

/-- `(p, q)` is not empty and `|αx + β| < 1` on all of it. -/
def arcEnds (α β p q : ℚ) : Bool :=
  decide (p < q) && posOn (some p) (some q) (-α, 1 - β) && posOn (some p) (some q) (α, 1 + β)

/-- No zero of `n` strictly between `p` and `q`: every root isolated in `[p, q]` is one of the ends. -/
def noZeroIv (p q : ℚ) (n : Poly ℚ) : Bool :=
  n != 0 && (Risch.Sturm.isolateIcc n p q).all fun c => c == .pt p || c == .pt q

/-- A rational function of `x` with no zero in `(p, q)`. -/
def ratIv (p q : ℚ) (a : DExpr) : Bool := match Risch.Analytic.ArcG0.evalR sVar 0 a with
  | some v => noZeroIv p q v.num
  | none => false

/-- The value of a rational function at the midpoint is positive. -/
def midPos (p q : ℚ) (a : DExpr) : Bool := match Risch.Analytic.ArcG0.evalR sVar 0 a with
  | some v => decide (0 < v.num.eval ((p + q) / 2) * v.den.eval ((p + q) / 2))
  | none => false

/-- A condition that holds at every point of `(p, q)`. -/
def condIv (p q : ℚ) : Cond → Bool
  | .ne0 a => condLine (.ne0 a) || ratIv p q a || (a matches .rpow _ _)  -- a real power, defined, is positive
  | .pos a => posL true a || csgn a == some true || (ratIv p q a && midPos p q a)
  | .absLt1 a => (linD a).any fun l => arcEnds l.1 l.2 p q
  | _ => false

/-- Every condition of the formula holds at every point of `(p, q)`. -/
def defIv (p q : ℚ) (d : DExpr) : Bool := (defCond d).all (condIv p q)

/-- **The check:** `checkArc`, the interval, and both formulas defined on all of it. -/
def checkArcIv (α β : ℚ) (cos : Bool) (e P : DExpr) (w : CheckQW) (p q : ℚ) : Bool :=
  checkArc α β cos e P w && arcEnds α β p q && defIv p q e && defIv p q P

theorem arcEnds_sound {α β p q : ℚ} (h : arcEnds α β p q = true) {t : ℝ} (ht : t ∈ Set.Ioo (p : ℝ) q) :
    |(α : ℝ) * t + β| < 1 := by
  simp only [arcEnds, Bool.and_eq_true] at h
  have hi : InIv (some p) (some q) t := ⟨by rintro a ⟨⟩; exact ht.1, by rintro b ⟨⟩; exact ht.2⟩
  have h1 := posOn_sound h.1.2 hi; have h2 := posOn_sound h.2 hi; push_cast at h1 h2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem noZeroIv_spec {p q : ℚ} {n : Poly ℚ} (h : noZeroIv p q n = true) {t : ℝ} (ht : t ∈ Set.Ioo (p : ℝ) q) :
    Polynomial.eval₂ (algebraMap ℚ ℝ) t n.toPoly ≠ 0 := by
  simp only [noZeroIv, Bool.and_eq_true, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  intro h0; obtain ⟨c, hc, hx⟩ := (Risch.Sturm.isolateIcc_spec h.1 p q).2.2.1 t ⟨ht.1.le, ht.2.le⟩
    (by rw [Risch.Sturm.toR, Polynomial.eval_map]; exact h0)
  rcases h.2 c hc with rfl | rfl <;> simp only [Risch.Sturm.Cell.set, Set.mem_singleton_iff] at hx
  exacts [ht.1.ne' hx, ht.2.ne hx]

theorem ratIv_spec {p q : ℚ} {a : DExpr} (h : ratIv p q a = true) {t : ℝ} (ht : t ∈ Set.Ioo (p : ℝ) q)
    (hd : a.DefinedAt e0 t) : a.val e0 t ≠ 0 := by
  unfold ratIv at h; split at h
  · rename_i v hv; intro h0; exact noZeroIv_spec h ht (by rw [← evalR_mul hv hd, h0, zero_mul])
  · cases h

theorem midPos_spec {p q : ℚ} {a : DExpr} (h : midPos p q a = true) (hd : a.DefinedAt e0 (((p + q) / 2 : ℚ) : ℝ)) :
    0 < a.val e0 (((p + q) / 2 : ℚ) : ℝ) := by
  unfold midPos at h; split at h
  · rename_i v hv; have k := evalR_mul hv hd
    have c : ∀ r : Poly ℚ, Polynomial.eval₂ (algebraMap ℚ ℝ) (((p + q) / 2 : ℚ) : ℝ) r.toPoly =
        ((r.eval ((p + q) / 2) : ℚ) : ℝ) := fun r => by
      rw [CompPoly.CPolynomial.eval_toPoly]; exact Polynomial.eval₂_at_apply (algebraMap ℚ ℝ) _
    rw [c, c] at k
    have hq : (0 : ℝ) < v.num.eval ((p + q) / 2) * v.den.eval ((p + q) / 2) := by exact_mod_cast of_decide_eq_true h
    rw [← k] at hq; nlinarith [sq_nonneg ((v.den.eval ((p + q) / 2) : ℚ) : ℝ)]
  · cases h

theorem condIv_pos {p q : ℚ} (hpq : p < q) {a : DExpr} (h : condIv p q (.pos a) = true)
    (hc : ∀ t ∈ Set.Ioo (p : ℝ) q, CondsAt e0 t (defCond a)) {t : ℝ} (ht : t ∈ Set.Ioo (p : ℝ) q) : 0 < a.val e0 t := by
  simp only [condIv, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with (h | h) | h
  · exact (posL_spec e0 t a _ h).2 rfl
  · obtain ⟨-, v, hv, sv⟩ := csgn_spec e0 h; rw [(hv t).1]; simpa using sv
  · have hm : (((p + q) / 2 : ℚ) : ℝ) ∈ Set.Ioo (p : ℝ) q := by constructor <;> (norm_cast; linarith)
    have hf : ContinuousOn (fun t => a.val e0 t) (Set.Ioo (p : ℝ) q) := fun s hs =>
      (derivD_hasDerivAt e0 s a (hc s hs)).continuousAt.continuousWithinAt
    by_contra hn
    obtain ⟨s, hs, h0⟩ := isPreconnected_Ioo.intermediate_value ht hm hf
      ⟨not_lt.1 hn, (midPos_spec h.2 (conds_defined e0 _ a (hc _ hm))).le⟩
    exact ratIv_spec h.1 hs (conds_defined e0 s a (hc s hs)) h0

theorem condIv_ne0 {p q : ℚ} {a : DExpr} (h : condIv p q (.ne0 a) = true) {t : ℝ} (ht : t ∈ Set.Ioo (p : ℝ) q)
    (hd : a.DefinedAt e0 t) : a.val e0 t ≠ 0 := by
  simp only [condIv, Bool.or_eq_true] at h
  rcases h with (h | h) | h
  · exact condLine_ne0 h hd
  · exact ratIv_spec h ht hd
  · split at h <;> [exact (Real.rpow_pos_of_pos hd.2 _).ne'; cases h]

theorem defIv_sound {p q : ℚ} (hpq : p < q) {d : DExpr} : defIv p q d = true →
    ∀ t ∈ Set.Ioo (p : ℝ) q, CondsAt e0 t (defCond d) := by
  unfold defIv; induction d with
  | x | param _ | rat _ | pi => intro _ _ _; simp [defCond, condsAt_nil]
  | add a b iha ihb | mul a b iha ihb =>
    intro h t ht; simp only [defCond, List.all_append, Bool.and_eq_true] at h
    rw [defCond, condsAt_append]; exact ⟨iha h.1 t ht, ihb h.2 t ht⟩
  | neg a ih | exp a ih | sin a ih | cos a ih | sinh a ih | cosh a ih | tanh a ih | sech a ih | arctan a ih => exact ih
  | inv a ih | abs a ih | coth a ih | csch a ih =>
    intro h t ht; simp only [defCond, List.all_cons, Bool.and_eq_true] at h
    rw [defCond, condsAt_cons]; exact ⟨condIv_ne0 h.1 ht (conds_defined e0 t _ (ih h.2 t ht)), ih h.2 t ht⟩
  | zpow a k ih =>
    intro h t ht; simp only [defCond, List.all_append, Bool.and_eq_true] at h
    rw [defCond, condsAt_append]; refine ⟨?_, ih h.2 t ht⟩
    split_ifs with hk
    · simp only [hk, ite_true, List.all_cons, List.all_nil, Bool.and_true] at h
      simp only [condsAt_cons, condsAt_nil, and_true]
      exact condIv_ne0 h.1 ht (conds_defined e0 t _ (ih h.2 t ht))
    · exact condsAt_nil
  | rpow a _ ih | log a ih =>
    intro h t ht; simp only [defCond, List.all_cons, Bool.and_eq_true] at h
    rw [defCond, condsAt_cons]; exact ⟨condIv_pos hpq h.1 (ih h.2) ht, ih h.2 t ht⟩
  | arcsin a ih | arccos a ih =>
    intro h t ht; simp only [defCond, condIv, List.all_cons, Bool.and_eq_true] at h
    obtain ⟨l, hl, k⟩ := (Option.any_eq_true _ _).1 h.1
    rw [defCond, condsAt_cons]
    exact ⟨show |a.val e0 t| < 1 from linD_val t a l hl ▸ arcEnds_sound k ht, ih h.2 t ht⟩
  | y =>
    intro h t ht; simpa [DExpr.val] using condIv_ne0 (p := p) (q := q) (a := .rat 0) (by simpa [defCond] using h) ht trivial
  | _ => intro h; simp [defCond, condIv] at h

/-- **What an accepted check proves:** on the whole of the open interval `(p, q)`, which is not empty, `|αx + β| < 1`, the
integrand and the printed formula are defined, and the formula has the integrand as its derivative. -/
theorem checkArcIv_sound {α β : ℚ} {cos : Bool} {e P : DExpr} {w : CheckQW} {p q : ℚ}
    (h : checkArcIv α β cos e P w p q = true) :
    p < q ∧ ∀ t ∈ Set.Ioo (p : ℝ) q, |(α : ℝ) * t + β| < 1 ∧ e.DefinedAt e0 t ∧ P.DefinedAt e0 t ∧
      HasDerivAt (fun s => P.val e0 s) (e.val e0 t) t := by
  simp only [checkArcIv, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hc, ha⟩, he⟩, hP⟩ := h
  have hpq : p < q := by simp only [arcEnds, Bool.and_eq_true, decide_eq_true_eq] at ha; exact ha.1.1
  have hI : ∀ t ∈ Set.Ioo (p : ℝ) q, |(α : ℝ) * t + β| < 1 ∧ e.DefinedAt e0 t ∧ P.DefinedAt e0 t := fun t ht =>
    ⟨arcEnds_sound ha ht, conds_defined e0 t e (defIv_sound hpq he t ht), conds_defined e0 t P (defIv_sound hpq hP t ht)⟩
  obtain ⟨-, F, ⟨_, -, hF⟩, hd⟩ := affine_printed_on hc
  refine ⟨hpq, fun t ht => ⟨(hI t ht).1, (hI t ht).2.1, (hI t ht).2.2, (hd t (hI t ht)).2.congr_of_eventuallyEq ?_⟩⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  simp [hF s (hI s hs), DForm.sumsVal]

end Risch.Display.Atoms
