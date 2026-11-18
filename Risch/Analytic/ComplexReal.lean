import Risch.Analytic.Complex
import Risch.Analytic.Real

/-!
# ADR 0040 stage A3c: A3-B (the complex bridge) and A3-H (the real-point headline)

Signed off by the lead (2026-11-18) as ADR 0040 draft v3 (statements: Appendix A, section
`Real`). `cbridge` was a goal with a plan in the draft; it is proved here by induction on `e`, as
ADR 0037's `bridge` (`Risch/Analytic/Real.lean`), with `Complex.exp ∘ F` and `Complex.log ∘ F`.

* **A3-B** `cbridge`: if every subterm's own condition of `e` holds in ADR 0026's real reading at
  `r`, then `e` is defined in `cS r` at `X r`, and its value is the germ of a function `F` analytic
  at `r` with `F t = realValAt t e` for real `t` near `r`.
* **A3-H** `integrateExpr_notElementary_real`: `integrateExpr`'s `notElementary` at real points,
  for every `F` analytic at `r` agreeing with the real function near `r`.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch.Build Risch.Interval

/-- A function analytic at `r` that is real on the real axis near `r` has its germ in the domain
`Cset r`; `real_mem` in the shape `cbridge` produces. -/
theorem real_mem_of_eq {r : ℝ} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F r) {v : ℝ → ℝ}
    (hv : ∀ᶠ t : ℝ in 𝓝 r, F t = (v t : ℂ)) : mk (r : ℂ) F hF.meromorphicAt ∈ Cset r :=
  real_mem hF (by filter_upwards [hv] with t ht; rw [ht]; exact Complex.ofReal_im _)

/-- `F^k` for an analytic `F`, as a germ (`k ≥ 0`, or `F r ≠ 0`). -/
theorem mk_zpow {r : ℝ} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F r) (k : ℤ) (hk : 0 ≤ k ∨ F r ≠ 0) :
    ∃ hFk : AnalyticAt ℂ (fun z => F z ^ k) r,
      mk (r : ℂ) F hF.meromorphicAt ^ k = mk (r : ℂ) (fun z => F z ^ k) hFk.meromorphicAt := by
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · refine ⟨by simpa using hF.fun_pow n, ?_⟩
    rw [zpow_natCast, mk_pow, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨by simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) r), ?_⟩
      simp only [Int.natCast_zero, neg_zero, zpow_zero]
      exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp)
    · have h0 : F r ≠ 0 := hk.resolve_left (by omega)
      have hp : AnalyticAt ℂ (fun z => F z ^ n) r := hF.fun_pow n
      have hp0 : F r ^ n ≠ 0 := pow_ne_zero n h0
      refine ⟨by simpa [zpow_neg, zpow_natCast] using hp.fun_inv hp0, ?_⟩
      rw [zpow_neg, zpow_natCast, mk_pow]
      rw [show mk (r : ℂ) (F ^ n) (hF.meromorphicAt.pow n) =
        mk (r : ℂ) (fun z => F z ^ n) hp.meromorphicAt from rfl, mk_inv _ hp hp0]
      exact (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by simp [zpow_neg, zpow_natCast])

/-- **A3-B (the complex bridge).** If every subterm's own condition of `e` holds in ADR 0026's
real reading at `r`, then `e` is defined in `cS r` at `X r`, and its value is the germ of a
function `F` analytic at `r`, real on the real axis near `r`, with `F t = realValAt t e` there.
Induction on `e` as `bridge` (`Risch/Analytic/Real.lean`), with `Complex.exp ∘ F` and
`Complex.log ∘ F` (`AnalyticAt.clog`: `F r = realValAt r a > 0` is in the slit plane);
`real_mem` for `exp`'s argument and for `log`'s value (`Complex.ofReal_log`), `Ec_mk`. -/
theorem cbridge (r : ℝ) (e : Expr) (h : ∀ s ∈ e.subterms, RealLocal r s) :
    e.Defined (cS r) (X (r : ℂ)) ∧ ∃ F : ℂ → ℂ, ∃ hF : AnalyticAt ℂ F r,
      e.eval (cS r) (X (r : ℂ)) = mk (r : ℂ) F hF.meromorphicAt ∧
      ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ) := by
  induction e with
  | x => exact ⟨trivial, id, analyticAt_id, rfl, Eventually.of_forall fun t => rfl⟩
  | rat q =>
    refine ⟨trivial, fun _ => (q : ℂ), analyticAt_const, ?_,
      Eventually.of_forall fun t => by simp [realValAt]⟩
    show ((q : M (r : ℂ))) = _
    rw [← map_ratCast (algebraMap ℂ (M (r : ℂ)))]
    rfl
  | add a b iha ihb =>
    obtain ⟨da, Fa, ha, ea, ra⟩ := iha fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inl hs)))
    obtain ⟨db, Fb, hb, eb, rb⟩ := ihb fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inr hs)))
    refine ⟨⟨da, db⟩, Fa + Fb, ha.add hb, by simp only [Expr.eval, ea, eb, mk_add], ?_⟩
    filter_upwards [ra, rb] with t h1 h2
    simp [realValAt, h1, h2]
  | mul a b iha ihb =>
    obtain ⟨da, Fa, ha, ea, ra⟩ := iha fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inl hs)))
    obtain ⟨db, Fb, hb, eb, rb⟩ := ihb fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inr hs)))
    refine ⟨⟨da, db⟩, Fa * Fb, ha.mul hb, by simp only [Expr.eval, ea, eb, mk_mul], ?_⟩
    filter_upwards [ra, rb] with t h1 h2
    simp [realValAt, h1, h2]
  | neg a iha =>
    obtain ⟨da, Fa, ha, ea, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.neg) rfl).2 (.inr hs))
    refine ⟨da, -Fa, ha.neg, by simp only [Expr.eval, ea, mk_neg], ?_⟩
    filter_upwards [ra] with t h1
    simp [realValAt, h1]
  | inv a iha =>
    obtain ⟨da, Fa, ha, ea, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inr hs))
    have h0 : realValAt r a ≠ 0 :=
      h _ ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inl rfl)) _ rfl
    have hFr : Fa r = (realValAt r a : ℂ) := ra.self_of_nhds
    have hF0 : Fa r ≠ 0 := by rw [hFr]; exact_mod_cast h0
    refine ⟨⟨da, ?_⟩, Fa⁻¹, ha.inv hF0, ?_, ?_⟩
    · show a.eval (cS r) (X (r : ℂ)) ≠ 0
      rw [ea]; exact mk_ne_zero _ ha hF0
    · simp only [Expr.eval, ea]
      exact mk_inv _ ha hF0
    · filter_upwards [ra] with t h1
      simp [realValAt, h1]
  | zpow a k iha =>
    obtain ⟨da, Fa, ha, ea, ra⟩ := iha fun s hs =>
      h s ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inr hs))
    have h0 : k < 0 → realValAt r a ≠ 0 := fun hk =>
      h _ ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inl rfl))
        (.nonzero a) (by simp [Expr.condOf, hk])
    have hFr : Fa r = (realValAt r a : ℂ) := ra.self_of_nhds
    have hk : 0 ≤ k ∨ Fa r ≠ 0 := by
      by_cases hk : k < 0
      · right; rw [hFr]; exact_mod_cast h0 hk
      · left; omega
    obtain ⟨hFk, ek⟩ := mk_zpow ha k hk
    refine ⟨⟨da, fun hk' => ?_⟩, fun z => Fa z ^ k, hFk, ?_, ?_⟩
    · show a.eval (cS r) (X (r : ℂ)) ≠ 0
      rw [ea]; exact mk_ne_zero _ ha (hk.resolve_left (by omega))
    · simp only [Expr.eval, ea]; exact ek
    · filter_upwards [ra] with t h1
      simp [realValAt, h1]
  | exp a iha =>
    obtain ⟨da, Fa, ha, ea, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.exp) rfl).2 (.inr hs))
    have hmem : mk (r : ℂ) Fa ha.meromorphicAt ∈ Cset r := real_mem_of_eq ha ra
    refine ⟨⟨da, ?_⟩, Complex.exp ∘ Fa, ha.cexp, ?_, ?_⟩
    · show a.eval (cS r) (X (r : ℂ)) ∈ Cset r
      rw [ea]; exact hmem
    · show Ec r (a.eval (cS r) (X (r : ℂ))) = _
      rw [ea, Ec_mk ha hmem]
    · filter_upwards [ra] with t h1
      simp [realValAt, h1, Complex.ofReal_exp]
  | log a iha =>
    obtain ⟨da, Fa, ha, ea, ra⟩ :=
      iha fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inr hs))
    have hpos : 0 < realValAt r a :=
      h _ ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inl rfl)) _ rfl
    have hFr : Fa r = (realValAt r a : ℂ) := ra.self_of_nhds
    have hslit : Fa r ∈ Complex.slitPlane := by
      rw [hFr]; exact Complex.ofReal_mem_slitPlane.2 hpos
    have hL : AnalyticAt ℂ (fun z => Complex.log (Fa z)) r := ha.clog hslit
    -- near `r` on `ℝ`, `Fa` is real and positive
    have hposn : ∀ᶠ t : ℝ in 𝓝 r, 0 < realValAt t a := by
      have hc : ContinuousAt (fun t : ℝ => (Fa t).re) r :=
        Complex.continuous_re.continuousAt.comp
          (ha.continuousAt.comp Complex.continuous_ofReal.continuousAt)
      have : ∀ᶠ t : ℝ in 𝓝 r, 0 < (Fa t).re :=
        hc.eventually (lt_mem_nhds (by show 0 < (Fa r).re; rw [hFr]; simpa using hpos))
      filter_upwards [this, ra] with t h1 h2
      rw [h2] at h1; simpa using h1
    have hLr : ∀ᶠ t : ℝ in 𝓝 r, Complex.log (Fa t) = (realValAt t (.log a) : ℂ) := by
      filter_upwards [ra, hposn] with t h1 h2
      rw [h1, realValAt, Complex.ofReal_log h2.le]
    have hLmem : mk (r : ℂ) _ hL.meromorphicAt ∈ Cset r := real_mem_of_eq hL hLr
    -- `Fa = exp (log Fa)` near `r`
    have hFne : ∀ᶠ z in 𝓝 (r : ℂ), Fa z ≠ 0 :=
      ha.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hslit)
    have hEL : Ec r (mk (r : ℂ) _ hL.meromorphicAt) = mk (r : ℂ) Fa ha.meromorphicAt := by
      rw [Ec_mk hL hLmem, mk_eq_mk]
      filter_upwards [nhdsWithin_le_nhds hFne] with z hz
      simp [Complex.exp_log hz]
    refine ⟨⟨da, ?_⟩, fun z => Complex.log (Fa z), hL, ?_, hLr⟩
    · show a.eval (cS r) (X (r : ℂ)) ∈ Pc r
      rw [ea, ← hEL]; exact mem_Pc hLmem
    · show Lgc r (a.eval (cS r) (X (r : ℂ))) = _
      rw [ea, ← hEL, Lgc_E hLmem]

/-- **A3-H (the real-point headline).** If `integrateExpr e` answers `notElementary`, then at
every real `r` where ADR 0026's real readings of `e`'s conditions hold, the real function
`t ↦ realValAt t e` near `r` is the restriction of a function analytic at `r`, and for **every**
such function `F` (its germ is unique: `mk_eq_of_real`), **no elementary germ at `r` is an
antiderivative of `F`**. Proved from A3-B and A3-T1. -/
theorem integrateExpr_notElementary_real (e : Expr) (c : RepCert) (o : RepOut)
    (h : repOf e c = .ok o) (hr : integrateExpr e = .ran c o h .notElementary) (r : ℝ)
    (hcond : ∀ cd ∈ e.conditions, cd.RealHoldsAt r) :
    (∃ F : ℂ → ℂ, AnalyticAt ℂ F r ∧ ∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) ∧
    ∀ (F : ℂ → ℂ) (hF : AnalyticAt ℂ F r), (∀ᶠ t : ℝ in 𝓝 r, F t = (realValAt t e : ℂ)) →
      ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧ g′ = mk (r : ℂ) F hF.meromorphicAt := by
  obtain ⟨hdef, F₀, hF₀, hev, hre⟩ :=
    cbridge r e (fun s hs => (realLocal_of_conditions r hcond) s hs)
  refine ⟨⟨F₀, hF₀, hre⟩, fun F hF hF' => ?_⟩
  have hFF : mk (r : ℂ) F hF.meromorphicAt = mk (r : ℂ) F₀ hF₀.meromorphicAt :=
    mk_eq_of_real hF hF₀ (by filter_upwards [hF', hre] with t h1 h2; rw [h1, h2])
  rw [hFF, ← hev]
  exact integrateExpr_notElementary_germ e c o h hr r (cS r) hdef

end Risch.Analytic
