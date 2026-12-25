import Risch.Display.Curve
import Risch.Display.AtomsSound
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-!
# A real branch through a checked point (ADR 0074 §17, for Preview.4; the lead, 2026-12-24)

`checkC`'s theorem (`checkC_antiderivAlongY`, `Proved.byC_sound`) speaks of every real branch of the curve on which the
conditions hold, and by itself does not say that there is one. Here: `branchAt C x₀ y₀ d f`, a computable check at one
rational point, gives an open interval around `x₀` and a branch through `(x₀, y₀)` on it along which every condition of
the formula `d` and of the integrand `f` holds. At the point `y` is the number `y₀`, so the conditions are those of the
formulas with `y₀` written for `y`, and the one-variable check `Atoms.condAt` decides them.
-/

namespace Risch.Display.Curve
open Risch Risch.Printed Risch.Display Risch.Display.Atoms Filter Topology

/-- `y₀` written for the curve variable. -/
def atY (y₀ : ℚ) : DExpr → DExpr
  | .y => .rat y₀
  | .x => .x | .param i => .param i | .rat q => .rat q | .pi => .pi | .algRoot P k => .algRoot P k
  | .add a b => .add (atY y₀ a) (atY y₀ b) | .mul a b => .mul (atY y₀ a) (atY y₀ b)
  | .neg a => .neg (atY y₀ a) | .inv a => .inv (atY y₀ a) | .zpow a k => .zpow (atY y₀ a) k
  | .rpow a q => .rpow (atY y₀ a) q | .exp a => .exp (atY y₀ a) | .log a => .log (atY y₀ a)
  | .abs a => .abs (atY y₀ a) | .sin a => .sin (atY y₀ a) | .cos a => .cos (atY y₀ a) | .tan a => .tan (atY y₀ a)
  | .cot a => .cot (atY y₀ a) | .sec a => .sec (atY y₀ a) | .csc a => .csc (atY y₀ a) | .sinh a => .sinh (atY y₀ a)
  | .cosh a => .cosh (atY y₀ a) | .tanh a => .tanh (atY y₀ a) | .coth a => .coth (atY y₀ a)
  | .sech a => .sech (atY y₀ a) | .csch a => .csch (atY y₀ a) | .arctan a => .arctan (atY y₀ a)
  | .arcsin a => .arcsin (atY y₀ a) | .arccos a => .arccos (atY y₀ a) | .floor a => .floor (atY y₀ a)

/-- A condition with `y₀` written for `y`. -/
def Cond.atY (y₀ : ℚ) : Cond → Cond
  | .ne0 a => .ne0 (Curve.atY y₀ a) | .pos a => .pos (Curve.atY y₀ a) | .cosNe0 a => .cosNe0 (Curve.atY y₀ a)
  | .sinNe0 a => .sinNe0 (Curve.atY y₀ a) | .absLt1 a => .absLt1 (Curve.atY y₀ a) | .nonInt a => .nonInt (Curve.atY y₀ a)
  | .rootOK P k => .rootOK P k | .denNe0 c => .denNe0 c

/-- The denominator and the value of a coefficient at a rational point, exactly. -/
def denQ (c : Lvl 0) (x₀ : ℚ) : ℚ := (show Frac ℚ from c).1.den.eval x₀
def valQ (c : Lvl 0) (x₀ : ℚ) : ℚ := (show Frac ℚ from c).1.num.eval x₀ / denQ c x₀

/-- **The check at one point**: every coefficient of `F` defined at `x₀`, `F(x₀, y₀) = 0`, `∂F/∂y (x₀, y₀) ≠ 0` (exact
rational arithmetic), no parameters, and every condition of the formula `d` and of the integrand `f` at the point. -/
def branchAt (C : CurveQ) (x₀ y₀ : ℚ) (d f : DExpr) : Bool :=
  C.F.all (fun c => denQ c x₀ != 0) &&
  (∑ i : Fin C.F.length, valQ (C.F.get i) x₀ * y₀ ^ (i : ℕ)) == 0 &&
  (∑ i : Fin C.F.length, (i : ℚ) * valQ (C.F.get i) x₀ * y₀ ^ ((i : ℕ) - 1)) != 0 &&
  parLt 0 d && parLt 0 f && (defCondY d ++ defCondY f).all fun c => condAt x₀ [] (Cond.atY y₀ c)

/-! ## The values at the point -/

theorem denQ_eq (c : Lvl 0) (x₀ : ℚ) :
    ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) (x₀ : ℝ) = (denQ c x₀ : ℝ) := by
  rw [denQ, CompPoly.CPolynomial.eval_toPoly]; exact Polynomial.eval₂_at_apply (algebraMap ℚ ℝ) x₀

theorem valQ_eq (c : Lvl 0) (x₀ : ℚ) : evalQ c x₀ = (valQ c x₀ : ℝ) := by
  have h : ((show Frac ℚ from c).1.num : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) (x₀ : ℝ) =
      (((show Frac ℚ from c).1.num.eval x₀ : ℚ) : ℝ) := by
    rw [CompPoly.CPolynomial.eval_toPoly]; exact Polynomial.eval₂_at_apply (algebraMap ℚ ℝ) x₀
  rw [evalQ, denQ_eq, h, valQ, Rat.cast_div]

variable {env : ℕ → ℝ} {yb : ℝ → ℝ} {t : ℝ} {y₀ : ℚ}

theorem val_atY (h : yb t = y₀) : ∀ a : DExpr, (atY y₀ a).val env t = a.valY env yb t := by
  intro a
  induction a with
  | y => simpa [atY, DExpr.val, DExpr.valY] using h.symm
  | add a b iha ihb | mul a b iha ihb => simp [atY, DExpr.val, DExpr.valY, iha, ihb]
  | _ => first
    | rfl
    | (rename_i ih; simp [atY, DExpr.val, DExpr.valY, ih])

theorem holdsY_of_atY (h : yb t = y₀) {c : Cond} (hc : (Cond.atY y₀ c).Holds env t) : Cond.HoldsY env yb t c := by
  cases c <;> simpa [Cond.atY, Cond.Holds, Cond.HoldsY, val_atY h] using hc

/-! ## The conditions stay true near the point -/

theorem cont_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

theorem conds_near (hy : ContinuousAt yb t) : ∀ a : DExpr, (∀ c ∈ defCondY a, Cond.HoldsY env yb t c) →
    ContinuousAt (fun s => a.valY env yb s) t ∧ ∀ᶠ s in 𝓝 t, ∀ c ∈ defCondY a, Cond.HoldsY env yb s c := by
  intro a
  induction a with
  | y => intro _; exact ⟨hy, by simp [defCondY]⟩
  | x => intro _; exact ⟨continuousAt_id, by simp [defCondY]⟩
  | param _ | rat _ | pi => intro _; exact ⟨continuousAt_const, by simp [defCondY]⟩
  | algRoot P k => intro h; exact ⟨continuousAt_const, .of_forall fun _ c hc => by
      have := h c hc; simp only [defCondY, List.mem_singleton] at hc; subst hc; exact this⟩
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [defCondY, List.forall_mem_append] at h ⊢
    obtain ⟨⟨ca, ea⟩, cb, eb⟩ := And.intro (iha h.1) (ihb h.2)
    exact ⟨by first | exact ca.add cb | exact ca.mul cb, ea.and eb⟩
  | neg a ih | exp a ih | sin a ih | cos a ih | sinh a ih | cosh a ih | arctan a ih =>
    intro h; obtain ⟨c, e⟩ := ih h
    exact ⟨by simp only [DExpr.valY]; fun_prop, e⟩
  | tanh a ih => intro h; exact ⟨cont_tanh.continuousAt.comp (ih h).1, (ih h).2⟩
  | sech a ih => intro h; exact ⟨(Real.continuous_cosh.continuousAt.comp (ih h).1).inv₀ (Real.cosh_pos _).ne', (ih h).2⟩
  | zpow a k ih =>
    intro h; simp only [defCondY, List.forall_mem_append] at h ⊢
    obtain ⟨c, e⟩ := ih h.2
    by_cases hk : k < 0
    · have h1 : a.valY env yb t ≠ 0 := h.1 (.ne0 a) (by simp [hk])
      refine ⟨c.zpow₀ k (.inl h1), .and ?_ e⟩
      filter_upwards [c.eventually_ne h1] with s hs
      simpa [hk, Cond.HoldsY] using hs
    · exact ⟨c.zpow₀ k (.inr (not_lt.mp hk)), .and (.of_forall fun _ => by simp [hk]) e⟩
  | inv a ih | coth a ih | csch a ih | abs a ih =>
    intro h; simp only [defCondY, List.forall_mem_cons] at h ⊢
    obtain ⟨c, e⟩ := ih h.2
    have h1 : a.valY env yb t ≠ 0 := h.1
    refine ⟨?_, (c.eventually_ne h1).and e⟩
    first
      | exact c.inv₀ h1
      | exact (cont_tanh.continuousAt.comp c).inv₀ (by
          show Real.tanh (a.valY env yb t) ≠ 0
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_ne_zero (by simpa [Real.sinh_eq_zero] using h1) (Real.cosh_pos _).ne')
      | exact (Real.continuous_sinh.continuousAt.comp c).inv₀ (by simpa [Real.sinh_eq_zero] using h1)
      | exact continuous_abs.continuousAt.comp c
  | rpow a q ih | log a ih =>
    intro h; simp only [defCondY, List.forall_mem_cons] at h ⊢
    obtain ⟨c, e⟩ := ih h.2
    have h1 : 0 < a.valY env yb t := h.1
    refine ⟨?_, (c.eventually (lt_mem_nhds h1)).and e⟩
    first
      | exact c.log h1.ne'
      | exact c.rpow_const (.inl h1.ne')
  | tan a ih | sec a ih =>
    intro h; simp only [defCondY, List.forall_mem_cons] at h ⊢
    obtain ⟨c, e⟩ := ih h.2
    have h1 : Real.cos (a.valY env yb t) ≠ 0 := h.1
    have hc := Real.continuous_cos.continuousAt.comp c
    refine ⟨?_, (hc.eventually_ne h1).and e⟩
    first
      | exact hc.inv₀ h1
      | exact (Real.continuous_sin.continuousAt.comp c).div hc h1
  | cot a ih | csc a ih =>
    intro h; simp only [defCondY, List.forall_mem_cons] at h ⊢
    obtain ⟨c, e⟩ := ih h.2
    have h1 : Real.sin (a.valY env yb t) ≠ 0 := h.1
    have hs := Real.continuous_sin.continuousAt.comp c
    refine ⟨?_, (hs.eventually_ne h1).and e⟩
    first
      | exact hs.inv₀ h1
      | exact (Real.continuous_cos.continuousAt.comp c).div hs h1
  | arcsin a ih | arccos a ih =>
    intro h; simp only [defCondY, List.forall_mem_cons] at h ⊢
    obtain ⟨c, e⟩ := ih h.2
    refine ⟨?_, ((continuous_abs.continuousAt.comp c).eventually (gt_mem_nhds h.1)).and e⟩
    first
      | exact Real.continuous_arcsin.continuousAt.comp c
      | exact Real.continuous_arccos.continuousAt.comp c
  | floor a ih =>
    intro h; simp only [defCondY, List.forall_mem_cons] at h ⊢
    obtain ⟨c, e⟩ := ih h.2
    have h1 : ∀ n : ℤ, a.valY env yb t ≠ n := h.1
    have hl : (⌊a.valY env yb t⌋ : ℝ) < a.valY env yb t := lt_of_le_of_ne (Int.floor_le _) (h1 _).symm
    have hm := (c.eventually (lt_mem_nhds hl)).and (c.eventually (gt_mem_nhds (Int.lt_floor_add_one _)))
    refine ⟨?_, .and ?_ e⟩
    · refine (continuousAt_const (y := (⌊a.valY env yb t⌋ : ℝ))).congr ?_
      filter_upwards [hm] with s hs
      simp only [DExpr.valY]; rw [Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩]
    · filter_upwards [hm] with s hs n hn
      rw [hn] at hs
      have a1 : ⌊a.valY env yb t⌋ < n := by exact_mod_cast hs.1
      have a2 : n < ⌊a.valY env yb t⌋ + 1 := by exact_mod_cast hs.2
      omega

/-! ## The branch -/

theorem contDiff_ev (p : Polynomial ℚ) : ContDiff ℝ 1 fun t : ℝ => p.eval₂ (algebraMap ℚ ℝ) t := by
  simp only [← Polynomial.eval_map]; simp only [Polynomial.eval_eq_sum_range]; fun_prop

/-- A coefficient of the curve is smooth where its denominator is not zero. -/
theorem contDiffAt_evalQ (c : Lvl 0) {t : ℝ}
    (h : ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t ≠ 0) : ContDiffAt ℝ 1 (evalQ c) t :=
  (contDiff_ev _).contDiffAt.div (contDiff_ev _).contDiffAt h

/-- **A real branch through a checked point.** If the check passes, there are an open interval `(p, q)` around `x₀` and a
real branch `yb` of `C` on it with `yb x₀ = y₀`, along which every condition of the formula `d` and of the integrand `f`
holds. (No parameter occurs in `d` or `f`, so `penv []`, which gives them all the value `0`, is no choice.) -/
theorem branchAt_sound {C : CurveQ} {x₀ y₀ : ℚ} {d f : DExpr} (h : branchAt C x₀ y₀ d f = true) :
    ∃ p q : ℝ, p < x₀ ∧ x₀ < q ∧ ∃ yb : ℝ → ℝ, IsBranch C (Set.Ioo p q) yb ∧ yb x₀ = y₀ ∧
      ∀ t ∈ Set.Ioo p q, (∀ c ∈ defCondY d, Cond.HoldsY (penv []) yb t c) ∧
        ∀ c ∈ defCondY f, Cond.HoldsY (penv []) yb t c := by
  simp only [branchAt, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hden, h0⟩, h1⟩, -⟩, -⟩, hco⟩ := h
  have hd0 : ∀ c ∈ C.F, ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) (x₀ : ℝ) ≠ 0 :=
    fun c hc => by rw [denQ_eq]; exact_mod_cast hden c hc
  have ev0 : C.ev x₀ y₀ = 0 := by simp only [CurveQ.ev, valQ_eq]; exact_mod_cast h0
  have evy0 : C.evy x₀ y₀ ≠ 0 := by simp only [CurveQ.evy, valQ_eq]; exact_mod_cast h1
  -- `F` as a function of two variables, and its derivative in `y`
  let F : ℝ × ℝ → ℝ := fun v => C.ev v.1 v.2
  let G : ℝ × ℝ → ℝ := fun v => C.evy v.1 v.2
  have ca : ∀ i : Fin C.F.length, ContDiffAt ℝ 1 (fun v : ℝ × ℝ => evalQ (C.F.get i) v.1) ((x₀ : ℝ), (y₀ : ℝ)) := fun i =>
    (contDiffAt_evalQ _ (hd0 _ (List.get_mem _ _))).comp ((x₀ : ℝ), (y₀ : ℝ)) contDiffAt_fst
  have cF : ContDiffAt ℝ 1 F ((x₀ : ℝ), (y₀ : ℝ)) :=
    ContDiffAt.sum fun i _ => (ca i).mul (contDiffAt_snd.pow _)
  have cG : ContinuousAt G ((x₀ : ℝ), (y₀ : ℝ)) :=
    (ContDiffAt.sum (n := 1) fun i _ => (contDiffAt_const.mul (ca i)).mul (contDiffAt_snd.pow _)).continuousAt
  have hy1 : HasDerivAt (fun u => C.ev x₀ u) (C.evy x₀ y₀) (y₀ : ℝ) := by
    refine (HasDerivAt.fun_sum (u := Finset.univ) (A := fun (i : Fin C.F.length) u => evalQ (C.F.get i) x₀ * u ^ (i : ℕ))
      fun i _ => (hasDerivAt_pow (i : ℕ) (y₀ : ℝ)).const_mul _).congr_deriv ?_
    exact Finset.sum_congr rfl fun i _ => by ring
  have hy2 : HasDerivAt (fun u => C.ev x₀ u) (fderiv ℝ F ((x₀ : ℝ), (y₀ : ℝ)) (0, 1)) (y₀ : ℝ) :=
    HasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => ((x₀ : ℝ), u)) (y₀ : ℝ)
      (cF.differentiableAt one_ne_zero).hasFDerivAt ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
  have inv : (fderiv ℝ F ((x₀ : ℝ), (y₀ : ℝ)) ∘L .inr ℝ ℝ ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ evy0), by ext; simp [hy1.unique hy2]⟩
  -- the implicit function, and what holds near `x₀`
  set yb := cF.implicitFunction one_ne_zero inv
  have y0 : yb x₀ = y₀ := cF.implicitFunction_apply_self one_ne_zero inv
  have cy : ContDiffAt ℝ 1 yb x₀ := cF.contDiffAt_implicitFunction one_ne_zero inv
  have e1 : ∀ᶠ s in 𝓝 (x₀ : ℝ), C.ev s (yb s) = 0 := by
    filter_upwards [cF.eventually_apply_implicitFunction one_ne_zero inv] with s hs using hs.trans ev0
  have e2 : ∀ᶠ s in 𝓝 (x₀ : ℝ), C.evy s (yb s) ≠ 0 := by
    have : ContinuousAt (fun s => G (s, yb s)) (x₀ : ℝ) :=
      ContinuousAt.comp (g := G) (f := fun s => (s, yb s)) (by simpa [y0] using cG) (continuousAt_id.prodMk cy.continuousAt)
    exact this.eventually_ne (by simpa [G, y0] using evy0)
  have e3 : ∀ᶠ s in 𝓝 (x₀ : ℝ), ∀ c ∈ C.F,
      ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) s ≠ 0 :=
    (C.F.finite_toSet.eventually_all).mpr fun c hc =>
      (contDiff_ev _).continuous.continuousAt.eventually_ne (hd0 c hc)
  have e4 : ∀ᶠ s in 𝓝 (x₀ : ℝ), ContinuousAt yb s :=
    (cy.eventually (by simp)).mono fun s hs => hs.continuousAt
  have hat : ∀ c ∈ defCondY d ++ defCondY f, Cond.HoldsY (penv []) yb x₀ c := fun c hc =>
    holdsY_of_atY y0 (condAt_spec (hco c hc))
  have e5 := (conds_near cy.continuousAt d fun c hc => hat c (List.mem_append_left _ hc)).2
  have e6 := (conds_near cy.continuousAt f fun c hc => hat c (List.mem_append_right _ hc)).2
  obtain ⟨p, q, hpq, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (e1.and (e2.and (e3.and (e4.and (e5.and e6)))))
  exact ⟨p, q, hpq.1, hpq.2, yb, ⟨isOpen_Ioo, fun s hs => (hsub hs).2.2.2.1.continuousWithinAt,
    fun s hs => ⟨(hsub hs).1, (hsub hs).2.1⟩, fun s hs => (hsub hs).2.2.1⟩, y0,
    fun s hs => (hsub hs).2.2.2.2⟩

end Risch.Display.Curve
