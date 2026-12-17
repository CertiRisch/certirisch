import Risch.Analytic.RiobooHalfQ

/-!
# ADR 0069 §25 (U4) R2-B: certificates on bounded open intervals with rational endpoints (signed off 2026-12-16, §25.8)

A polynomial is certified positive on `(b₁, b₂)` (zeros allowed at the endpoints: poles of `e` there) by reducing to
R2-H: with `u = (s − b₁)/(b₂ − s)`, which maps `(b₁, b₂)` onto `(0, ∞)`, the checker computes the Möbius transform
`p̃(u) = (1 + u)^{deg p}·p((b₁ + b₂u)/(1 + u)) = Σₖ pₖ (b₁ + b₂u)ᵏ (1 + u)^{deg p − k}` and checks R2-H's D-PH witness
for `p̃` on `(0, ∞)`, and `b₁ < b₂`. R2Q-B: R2Q-H's conclusion on `(b₁, b₂)`.
-/

namespace Risch.Analytic.A6r

open Risch Risch.Build Risch.Interval Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Filter Topology Polynomial

/-! ## The Möbius map and positivity on a bounded interval -/

/-- **D-MB (checker).** `Σₖ pₖ·(b₁ + b₂u)ᵏ·(1 + u)^{deg p − k}`, computed. -/
def moebP (p : Poly ℚ) (b1 b2 : ℚ) : Poly ℚ :=
  ((List.range (p.natDegree + 1)).map fun k => CompPoly.CPolynomial.C (p.coeff k) *
    (CompPoly.CPolynomial.C b1 + CompPoly.CPolynomial.C b2 * CompPoly.CPolynomial.X) ^ k *
    (CompPoly.CPolynomial.C 1 + CompPoly.CPolynomial.X) ^ (p.natDegree - k)).sum

/-- **D-PCB (checker).** `b₁ < b₂` and R2-H's witness for the Möbius transform on `(0, ∞)`. -/
def checkPosB (p : Poly ℚ) (b1 b2 : ℚ) (w : PosWH) : Bool :=
  decide (b1 < b2) && checkPosH (moebP p b1 b2) 0 true w

theorem evalR_eq_sum (p : Poly ℚ) (s : ℝ) :
    evalR p s = ∑ k ∈ Finset.range (p.natDegree + 1), (p.coeff k : ℝ) * s ^ k := by
  rw [evalR, Polynomial.eval_eq_sum_range' (n := p.natDegree + 1)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [toR, RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      CompPoly.CPolynomial.ringEquiv_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    rw [CompPoly.CPolynomial.coeff_toPoly, eq_ratCast]
  · refine lt_of_le_of_lt (Polynomial.natDegree_map_le) ?_
    simp [CompPoly.CPolynomial.ringEquiv_apply, CompPoly.CPolynomial.natDegree_toPoly]

/-- **The Möbius transform's value.** At `u` with `1 + u ≠ 0`: `p̃(u) = (1 + u)^{deg p}·p((b₁ + b₂u)/(1 + u))`. -/
theorem evalR_moebP (p : Poly ℚ) (b1 b2 : ℚ) {u : ℝ} (hu : 1 + u ≠ 0) :
    evalR (moebP p b1 b2) u = (1 + u) ^ p.natDegree * evalR p ((b1 + b2 * u) / (1 + u)) := by
  rw [moebP, evalR_sum, List.map_map, evalR_eq_sum, Finset.mul_sum, list_range_sum' (R := ℝ)]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [Function.comp_apply, evalR, map_mul, map_pow, map_add, toR_C, toR_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Rat.cast_one]
  have hpow : (1 + u) ^ p.natDegree = (1 + u) ^ (p.natDegree - k) * (1 + u) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk']
  rw [hpow, div_pow]
  field_simp

/-- **R2B-P (soundness).** An accepted witness: `p > 0` on `(b₁, b₂)`. -/
theorem checkPosB_sound {p : Poly ℚ} {b1 b2 : ℚ} {w : PosWH} (h : checkPosB p b1 b2 w = true) {s : ℝ}
    (hs : s ∈ Set.Ioo (b1 : ℝ) b2) : 0 < evalR p s := by
  simp only [checkPosB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, hw⟩ := h
  have hb : (0 : ℝ) < b2 - s := by linarith [hs.2]
  set u : ℝ := (s - b1) / (b2 - s) with huv
  have hu : 0 < u := div_pos (by linarith [hs.1]) hb
  have h1u : (0 : ℝ) < 1 + u := by linarith
  have hsu : ((b1 : ℝ) + b2 * u) / (1 + u) = s := by
    rw [div_eq_iff h1u.ne', huv]; field_simp; ring
  have hpos := checkPosH_sound hw (t := u) (by simpa [halfLine] using hu)
  rw [evalR_moebP p b1 b2 h1u.ne', hsu] at hpos
  exact pos_of_mul_pos_right hpos (pow_nonneg h1u.le _)

/-- **D-NWB / D-CB (checker).** Nonvanishing and conditions on `(b₁, b₂)`, as R2-H's. -/
def checkNzB (p : Poly ℚ) (b1 b2 : ℚ) (w : NzWH) : Bool := checkPosB (if w.neg then -p else p) b1 b2 w.w

theorem checkNzB_sound {p : Poly ℚ} {b1 b2 : ℚ} {w : NzWH} (h : checkNzB p b1 b2 w = true) {s : ℝ}
    (hs : s ∈ Set.Ioo (b1 : ℝ) b2) : evalR p s ≠ 0 := by
  have := checkPosB_sound h hs
  split_ifs at this
  · simp only [evalR, map_neg, Polynomial.eval_neg] at this; simp only [evalR]; linarith
  · exact this.ne'

def checkCondB (cd : Expr.Cond) (b1 b2 : ℚ) (w : NzWH) : Bool :=
  match cd with
  | .nonzero a => match polyOf a with
    | some p => checkNzB p b1 b2 w
    | none => false
  | .logArg a => match polyOf a with
    | some p => !w.neg && checkPosB p b1 b2 w.w
    | none => false
  | .expArg _ => true

theorem checkCondB_sound {cd : Expr.Cond} {b1 b2 : ℚ} {w : NzWH} (h : checkCondB cd b1 b2 w = true) {t : ℝ}
    (ht : t ∈ Set.Ioo (b1 : ℝ) b2) : cd.RealHoldsAt t := by
  cases cd with
  | nonzero a =>
    simp only [checkCondB] at h
    split at h
    · next p hp =>
      show realValAt t a ≠ 0
      rw [polyOf_sound hp t]; exact checkNzB_sound h ht
    · cases h
  | logArg a =>
    simp only [checkCondB] at h
    split at h
    · next p hp =>
      simp only [Bool.and_eq_true] at h
      show 0 < realValAt t a
      rw [polyOf_sound hp t]; exact checkPosB_sound h.2 ht
    · cases h
  | expArg a => trivial

/-! ## The bounded-interval certificate -/

/-- **D-RCB (certificate language).** `RiobooCertQL`'s witnesses with rational endpoints `b1 < b2`, and
bounded-interval witnesses per listed polynomial and per condition of `e`. -/
structure RiobooCertQB where
  d : ℚ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWQ
  b1 : ℚ
  b2 : ℚ
  nzW : List NzWH
  condW : List NzWH

/-- Its witnesses as an interval certificate with generator `x` (the interval fields unused). -/
def RiobooCertQB.toQ (cert : RiobooCertQB) : RiobooCertQ := ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩

/-- **D-RKB (checker, trust base).** As `checkRiobooQL`, with every listed polynomial and every condition of `e`
certified on the open interval. -/
def checkRiobooQB (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQB) :
    Bool :=
  let θ := Lvl.x n
  let nz := nonzeroPolysQ cert.d cert.v cert.logs cert.rootW
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d θ p.1 p.2) &&
  nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNzB p.1 cert.b1 cert.b2 p.2) &&
  e.conditions.length == cert.condW.length &&
  (e.conditions.zip cert.condW).all (fun p => checkCondB p.1 cert.b1 cert.b2 p.2)

theorem checkRiobooQB_spec {e : Expr} {n : ℕ} {T : Tower n} {f : Lvl n} {c : TowerIntegralCert T f}
    {cert : RiobooCertQB} (hk : checkRiobooQB e c cert = true) :
    c.v = polyIn (Lvl.x n) cert.v.1 / polyIn (Lvl.x n) cert.v.2 ∧ c.logs.length = cert.logs.length ∧
    (∀ p ∈ c.logs.zip cert.logs, p.1.2 = polyIn (Lvl.x n) p.2.1 / polyIn (Lvl.x n) p.2.2) ∧
    c.roots.length = cert.rootW.length ∧
    (∀ p ∈ c.roots.zip cert.rootW, checkRootWQ cert.d (Lvl.x n) p.1 p.2 = true) ∧
    (∀ t ∈ Set.Ioo (cert.b1 : ℝ) cert.b2, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
    ∀ t ∈ Set.Ioo (cert.b1 : ℝ) cert.b2, ∀ q ∈ nonzeroPolysQ cert.d cert.v cert.logs cert.rootW, evalR q t ≠ 0 := by
  simp only [checkRiobooQB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv, hll⟩, hlog⟩, hrl⟩, hroot⟩, hnl⟩, hnz⟩, hcl⟩, hcw⟩ := hk
  refine ⟨hv, hll, hlog, hrl, hroot, fun t ht cd hcd => ?_, fun t ht q hq => ?_⟩
  · obtain ⟨w, hw⟩ := zip_all_left hcl (P := fun cd w => checkCondB cd cert.b1 cert.b2 w = true) hcw cd hcd
    exact checkCondB_sound hw ht
  · obtain ⟨w, hw⟩ := zip_all_left hnl (P := fun q w => checkNzB q cert.b1 cert.b2 w = true) hnz q hq
    exact checkNzB_sound hw ht

/-- **R2Q-B (the bounded-interval, checked).** If `integrateExpr e` answers `integral` and the bounded-interval certificate is
accepted, then on `J = (b, ∞)` (or `(−∞, b)`) `e`'s conditions hold, and the real form `H` read off the certificate
(as R2Q-L) is an antiderivative of `realValAt · e` on `J`: `∫_a^{a′} = H a′ − H a` for `a, a′ ∈ J`. -/
theorem integrateExpr_boundedQ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQB)
    (hk : checkRiobooQB e c cert = true) :
    let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
      (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
    let J := Set.Ioo (cert.b1 : ℝ) cert.b2
    (∀ t ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
      (∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a) ∧
      ∀ t ∈ J, HasDerivAt H (realValAt t e) t := by
  intro H J
  obtain ⟨hv, hll, hlog, hrl, hroot, hcond, hnzL⟩ := checkRiobooQB_spec hk
  have hg : gFn e o.vals cert.toQ.gen = id := funext fun t => rfl
  have hJo : IsOpen J := isOpen_Ioo
  have hI : ∀ a ∈ J, ∀ a' ∈ J, ∫ x in a..a', realValAt x e = H a' - H a := by
    intro a ha a' ha'
    have := definiteQ_core e rc o h c hc hr cert.toQ rfl hv hll hlog hrl hroot hJo
      isPreconnected_Ioo
      (fun t ht => ⟨fun q hq => hnzL t ht q hq, hcond t ht, fun cd hcd => by
        simp [genExpr, RiobooCertQB.toQ, Expr.post, Expr.ins, Expr.conditions, Expr.subterms] at hcd⟩) ha ha'
    rw [hg] at this
    exact this
  refine ⟨hcond, hI, fun t ht => ?_⟩
  have hgc : ContinuousOn (fun x => realValAt x e) J := integrand_continuousOn e hJo hcond
  have hnhds : J ∈ 𝓝 t := hJo.mem_nhds ht
  have hint : ∀ u ∈ J, IntervalIntegrable (fun x => realValAt x e) MeasureTheory.volume t u := fun u hu =>
    (hgc.mono (Set.ordConnected_Ioo.uIcc_subset ht hu)).intervalIntegrable
  have hd : HasDerivAt (fun u => H t + ∫ x in t..u, realValAt x e) (realValAt t e) t := by
    exact (intervalIntegral.integral_hasDerivAt_right (hint t ht)
      (hgc.stronglyMeasurableAtFilter hJo t ht) (hgc.continuousAt hnhds)).const_add _
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hnhds] with u hu
  simp only [hI t ht u hu]; ring

end Risch.Analytic.A6r
