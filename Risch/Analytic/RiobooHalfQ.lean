import Risch.Analytic.RiobooCheckQ

/-!
# ADR 0069 stage R2-H: half-line certificates (signed off 2026-12-16, §23.2, §23.7)

R2-Q's whole-line certificate on a half-line `(b, ∞)` or `(−∞, b)` (`b ∈ ℚ`, decision H1 (a)). A polynomial is
certified positive on the open half-line by D-PH: with `s = x − b` (or `b − x`), the checker computes the shift
`p(b ± s)` itself and checks `p(b ± s) = s^m·(c + Σ wᵢ·sᵢ² + s·Σ w′ⱼ·tⱼ²)` with `c > 0`, `wᵢ, w′ⱼ ≥ 0`; `m` lets `p`
vanish at a rational endpoint (a pole of `e` there). R2Q-H: on the half-line, `e`'s conditions hold and the real form
read off the certificate is an antiderivative.
-/

namespace Risch.Analytic.A6r

open Risch Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Filter Topology Polynomial

/-! ## D-PH: positivity on a half-line -/

/-- **D-PH (certificate language).** `p(b ± s) = s^m·(σ₀(s) + s·σ₁(s))`: `w0` is `σ₀` (R2-Q's `PosW`: `c > 0` plus a
weighted sum of squares), `w1` is `σ₁` (a weighted sum of squares). -/
structure PosWH where
  m : ℕ
  w0 : PosW
  w1 : List (ℚ × Poly ℚ)

/-- **D-SH (checker).** The shift `p(b + s)` (`up`) or `p(b − s)`, computed. -/
def shiftP (p : Poly ℚ) (b : ℚ) (up : Bool) : Poly ℚ :=
  CompPoly.CPolynomial.eval₂Hom CompPoly.CPolynomial.CHom
    (CompPoly.CPolynomial.C b + (if up then CompPoly.CPolynomial.X else -CompPoly.CPolynomial.X)) p

/-- A weighted sum of squares as a polynomial. -/
def wsos (l : List (ℚ × Poly ℚ)) : Poly ℚ := (l.map fun x => CompPoly.CPolynomial.C x.1 * (x.2 * x.2)).sum

/-- **D-PCH (checker).** The witness's identity (with the computed shift) and signs. -/
def checkPosH (p : Poly ℚ) (b : ℚ) (up : Bool) (w : PosWH) : Bool :=
  decide (0 < w.w0.c) && w.w0.sq.all (fun x => decide (0 ≤ x.1)) && w.w1.all (fun x => decide (0 ≤ x.1)) &&
    decide (shiftP p b up = CompPoly.CPolynomial.X ^ w.m *
      (CompPoly.CPolynomial.C w.w0.c + wsos w.w0.sq + CompPoly.CPolynomial.X * wsos w.w1))

/-- The open half-line of a side. -/
def halfLine (b : ℚ) (up : Bool) : Set ℝ := if up then Set.Ioi (b : ℝ) else Set.Iio (b : ℝ)

theorem toR_X' : toR CompPoly.CPolynomial.X = Polynomial.X := toR_X

/-- **The shift's value.** -/
theorem evalR_shiftP (p : Poly ℚ) (b : ℚ) (up : Bool) (s : ℝ) :
    evalR (shiftP p b up) s = evalR p (b + if up then s else -s) := by
  let ψ : Poly ℚ →+* ℝ := (Polynomial.evalRingHom s).comp (toR.comp (CompPoly.CPolynomial.eval₂Hom
    CompPoly.CPolynomial.CHom (CompPoly.CPolynomial.C b + (if up then CompPoly.CPolynomial.X else -CompPoly.CPolynomial.X))))
  let φ : Poly ℚ →+* ℝ := (Polynomial.evalRingHom ((b : ℝ) + if up then s else -s)).comp toR
  have hext : ψ.comp (CompPoly.CPolynomial.ringEquiv (R := ℚ)).symm.toRingHom =
      φ.comp (CompPoly.CPolynomial.ringEquiv (R := ℚ)).symm.toRingHom := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · exact RingHom.congr_fun (RingHom.ext_rat ((ψ.comp (CompPoly.CPolynomial.ringEquiv (R := ℚ)).symm.toRingHom).comp
        Polynomial.C) ((φ.comp (CompPoly.CPolynomial.ringEquiv (R := ℚ)).symm.toRingHom).comp Polynomial.C)) c
    · have hX : (CompPoly.CPolynomial.ringEquiv (R := ℚ)).symm Polynomial.X = CompPoly.CPolynomial.X := by
        apply (CompPoly.CPolynomial.ringEquiv (R := ℚ)).injective
        simp [CompPoly.CPolynomial.ringEquiv_apply, CompPoly.CPolynomial.X_toPoly]
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hX, ψ, φ,
        CompPoly.CPolynomial.eval₂Hom_X, map_add, toR_C, toR_X', Polynomial.coe_evalRingHom, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      split_ifs <;> simp [toR_X']
  have := RingHom.congr_fun hext ((CompPoly.CPolynomial.ringEquiv (R := ℚ)) p)
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply] at this
  exact this

theorem evalR_wsos_nonneg {l : List (ℚ × Poly ℚ)} (hl : ∀ x ∈ l, 0 ≤ x.1) (t : ℝ) : 0 ≤ evalR (wsos l) t := by
  rw [wsos, evalR_sum, List.map_map]
  exact List.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    simp only [Function.comp_apply, evalR_C_mul]
    simp only [evalR, map_mul, Polynomial.eval_mul]
    exact mul_nonneg (by exact_mod_cast hl x hx) (mul_self_nonneg _)

/-- **R2H-P (soundness).** An accepted witness: `p > 0` on the open half-line. -/
theorem checkPosH_sound {p : Poly ℚ} {b : ℚ} {up : Bool} {w : PosWH} (h : checkPosH p b up w = true) {t : ℝ}
    (ht : t ∈ halfLine b up) : 0 < evalR p t := by
  simp only [checkPosH, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hc, hw0⟩, hw1⟩, hid⟩ := h
  set s : ℝ := if up then t - b else b - t with hs
  have hspos : 0 < s := by
    unfold halfLine at ht; rw [hs]; split_ifs at ht ⊢ <;> simp at ht <;> linarith
  have ht' : t = b + if up then s else -s := by rw [hs]; split_ifs <;> ring
  rw [ht', ← evalR_shiftP, hid]
  simp only [evalR, map_mul, map_pow, map_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    toR_X', Polynomial.eval_X, toR_C, Polynomial.eval_C]
  have h0 := evalR_wsos_nonneg hw0 s
  have h1 := evalR_wsos_nonneg hw1 s
  simp only [evalR] at h0 h1
  have hc' : (0 : ℝ) < w.w0.c := by exact_mod_cast hc
  positivity

/-- **D-NWH (certificate language).** Nonvanishing on a half-line: a D-PH witness for `p` or (`neg`) for `−p`. -/
structure NzWH where
  neg : Bool
  w : PosWH

def checkNzH (p : Poly ℚ) (b : ℚ) (up : Bool) (w : NzWH) : Bool := checkPosH (if w.neg then -p else p) b up w.w

theorem checkNzH_sound {p : Poly ℚ} {b : ℚ} {up : Bool} {w : NzWH} (h : checkNzH p b up w = true) {t : ℝ}
    (ht : t ∈ halfLine b up) : evalR p t ≠ 0 := by
  have := checkPosH_sound h ht
  split_ifs at this
  · simp only [evalR, map_neg, Polynomial.eval_neg] at this; simp only [evalR]; linarith
  · exact this.ne'

/-- **D-CH (checker).** A condition of `e` on the half-line: `nonzero` by D-NWH, `logArg` by D-PH, `expArg` holds. -/
def checkCondH (cd : Expr.Cond) (b : ℚ) (up : Bool) (w : NzWH) : Bool :=
  match cd with
  | .nonzero a => match polyOf a with
    | some p => checkNzH p b up w
    | none => false
  | .logArg a => match polyOf a with
    | some p => !w.neg && checkPosH p b up w.w
    | none => false
  | .expArg _ => true

theorem checkCondH_sound {cd : Expr.Cond} {b : ℚ} {up : Bool} {w : NzWH} (h : checkCondH cd b up w = true) {t : ℝ}
    (ht : t ∈ halfLine b up) : cd.RealHoldsAt t := by
  cases cd with
  | nonzero a =>
    simp only [checkCondH] at h
    split at h
    · next p hp =>
      show realValAt t a ≠ 0
      rw [polyOf_sound hp t]; exact checkNzH_sound h ht
    · cases h
  | logArg a =>
    simp only [checkCondH] at h
    split at h
    · next p hp =>
      simp only [Bool.and_eq_true] at h
      show 0 < realValAt t a
      rw [polyOf_sound hp t]; exact checkPosH_sound h.2 ht
    · cases h
  | expArg a => trivial

/-! ## The half-line certificate -/

/-- **D-RCH (certificate language).** `RiobooCertQL`'s witnesses with a side (`up`: `(b, ∞)`) and a rational
endpoint `b`, and half-line witnesses per listed polynomial and per condition of `e`. -/
structure RiobooCertQH where
  d : ℚ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWQ
  up : Bool
  b : ℚ
  nzW : List NzWH
  condW : List NzWH

/-- Its witnesses as an interval certificate with generator `x` (the interval fields unused). -/
def RiobooCertQH.toQ (cert : RiobooCertQH) : RiobooCertQ := ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩

/-- **D-RKH (checker, trust base).** As `checkRiobooQL`, with every listed polynomial and every condition of `e`
certified on the half-line. -/
def checkRiobooQH (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQH) :
    Bool :=
  let θ := Lvl.x n
  let nz := nonzeroPolysQ cert.d cert.v cert.logs cert.rootW
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d θ p.1 p.2) &&
  nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNzH p.1 cert.b cert.up p.2) &&
  e.conditions.length == cert.condW.length &&
  (e.conditions.zip cert.condW).all (fun p => checkCondH p.1 cert.b cert.up p.2)

theorem checkRiobooQH_spec {e : Expr} {n : ℕ} {T : Tower n} {f : Lvl n} {c : TowerIntegralCert T f}
    {cert : RiobooCertQH} (hk : checkRiobooQH e c cert = true) :
    c.v = polyIn (Lvl.x n) cert.v.1 / polyIn (Lvl.x n) cert.v.2 ∧ c.logs.length = cert.logs.length ∧
    (∀ p ∈ c.logs.zip cert.logs, p.1.2 = polyIn (Lvl.x n) p.2.1 / polyIn (Lvl.x n) p.2.2) ∧
    c.roots.length = cert.rootW.length ∧
    (∀ p ∈ c.roots.zip cert.rootW, checkRootWQ cert.d (Lvl.x n) p.1 p.2 = true) ∧
    (∀ t ∈ halfLine cert.b cert.up, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
    ∀ t ∈ halfLine cert.b cert.up, ∀ q ∈ nonzeroPolysQ cert.d cert.v cert.logs cert.rootW, evalR q t ≠ 0 := by
  simp only [checkRiobooQH, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv, hll⟩, hlog⟩, hrl⟩, hroot⟩, hnl⟩, hnz⟩, hcl⟩, hcw⟩ := hk
  refine ⟨hv, hll, hlog, hrl, hroot, fun t ht cd hcd => ?_, fun t ht q hq => ?_⟩
  · obtain ⟨w, hw⟩ := zip_all_left hcl (P := fun cd w => checkCondH cd cert.b cert.up w = true) hcw cd hcd
    exact checkCondH_sound hw ht
  · obtain ⟨w, hw⟩ := zip_all_left hnl (P := fun q w => checkNzH q cert.b cert.up w = true) hnz q hq
    exact checkNzH_sound hw ht

theorem halfLine_open (b : ℚ) (up : Bool) : IsOpen (halfLine b up) := by
  unfold halfLine; split_ifs; exacts [isOpen_Ioi, isOpen_Iio]

theorem halfLine_ord (b : ℚ) (up : Bool) : (halfLine b up).OrdConnected := by
  unfold halfLine; split_ifs; exacts [Set.ordConnected_Ioi, Set.ordConnected_Iio]

theorem halfLine_preconnected (b : ℚ) (up : Bool) : IsPreconnected (halfLine b up) := by
  unfold halfLine; split_ifs; exacts [isPreconnected_Ioi, isPreconnected_Iio]

/-- **R2Q-H (the half-line, checked).** If `integrateExpr e` answers `integral` and the half-line certificate is
accepted, then on `J = (b, ∞)` (or `(−∞, b)`) `e`'s conditions hold, and the real form `H` read off the certificate
(as R2Q-L) is an antiderivative of `realValAt · e` on `J`: `∫_a^{a′} = H a′ − H a` for `a, a′ ∈ J`. -/
theorem integrateExpr_halfQ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQH)
    (hk : checkRiobooQH e c cert = true) :
    let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
      (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
    let J := halfLine cert.b cert.up
    (∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
      (∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a) ∧
      ∀ t ∈ J, HasDerivAt H (realValAt t e) t := by
  intro H J
  obtain ⟨hv, hll, hlog, hrl, hroot, hcond, hnzL⟩ := checkRiobooQH_spec hk
  have hg : gFn e o.vals cert.toQ.gen = id := funext fun t => rfl
  have hJo := halfLine_open cert.b cert.up
  have hI : ∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a := by
    intro a ha a' ha'
    have := definiteQ_core e rc o h c hc hr cert.toQ rfl hv hll hlog hrl hroot hJo
      (halfLine_preconnected cert.b cert.up)
      (fun t ht => ⟨fun q hq => hnzL t ht q hq, hcond t ht, fun cd hcd => by
        simp [genExpr, RiobooCertQH.toQ, Expr.post, Expr.ins, Expr.conditions, Expr.subterms] at hcd⟩) ha ha'
    rw [hg] at this
    exact this
  refine ⟨hcond, hI, fun t ht => ?_⟩
  have hgc : ContinuousOn (fun x => realValAt x e) J := integrand_continuousOn e hJo hcond
  have hnhds : J ∈ 𝓝 t := hJo.mem_nhds ht
  have hint : ∀ u ∈ J, IntervalIntegrable (fun x => realValAt x e) MeasureTheory.volume t u := fun u hu =>
    (hgc.mono ((halfLine_ord cert.b cert.up).uIcc_subset ht hu)).intervalIntegrable
  have hd : HasDerivAt (fun u => H t + ∫ x in t..u, realValAt x e) (realValAt t e) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (hint t ht)
      (hgc.stronglyMeasurableAtFilter hJo t ht) (hgc.continuousAt hnhds)).const_add _
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with u hu
  simp only [hI t ht u hu]; ring

end Risch.Analytic.A6r
