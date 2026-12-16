import Risch.Analytic.RiobooCheck

/-!
# ADR 0069 stage R2-Q: Rioboo certificates over quadratic fields (trust base; for sign-off before merging)

The design signed off by the lead (ADR 0069 §20, §20.6, 2026-12-16): new checkers beside R2's (`RiobooCheck.lean`,
unchanged).

* **(Q1)** roots in `ℚ(√−d)`: a pair `(a, b)` denotes `a + b√d·i` (`d > 0` rational); `checkRootsQ`.
* **(Q2)** chains over `ℚ(√d)[x]`: polynomials as pairs `(p, q) ↦ p + q√d`; `checkChainQ` compares products of
  pairs, and nonzero-ness by the norm `p² − d·q²` (so a perfect-square `d` cannot fake a nonzero divisor).
* **(Q3)** the interval certificate `RiobooCertQ`, its checker `checkRiobooQ`, and R2Q-I `integrateExpr_definiteQ`.
* **(Q4)** the whole-line certificate `RiobooCertQL` (positivity on `ℝ` by weighted sums of squares, `e`'s conditions
  read as polynomials by `polyOf`), its checker `checkRiobooQL`, R2Q-L `integrateExpr_lineQ`, and R2Q-T
  `trig_floor_checked` (`RiobooTrigQ.lean`).
-/

open Polynomial Filter Topology

namespace Risch.Analytic.A6r

open Risch Risch.Build Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c Risch.Interval

/-! ## Part 1 (Q2): polynomials over `ℚ(√d)` as pairs, and the chain checker -/

/-- **D-QP.** A polynomial over `ℚ(√d)`: a pair `(p, q)` denotes `p + q·√d`. -/
abbrev QPoly := Poly ℚ × Poly ℚ

/-- Product in `ℚ(√d)[x]`. -/
def qmul (d : ℚ) (u v : QPoly) : QPoly :=
  (u.1 * v.1 + CompPoly.CPolynomial.C d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1)

/-- The norm `p² − d·q²` (in `ℚ[x]`): nonzero iff the image is, for `d ≥ 0`. -/
def qnorm (d : ℚ) (u : QPoly) : Poly ℚ := u.1 * u.1 - CompPoly.CPolynomial.C d * (u.2 * u.2)

/-- **D-QR.** The real polynomial a pair denotes: `toR p + √d·toR q`. -/
noncomputable def toRd (d : ℚ) (u : QPoly) : ℝ[X] := toR u.1 + Polynomial.C (Real.sqrt d) * toR u.2

theorem toR_C (c : ℚ) : toR (CompPoly.CPolynomial.C c) = Polynomial.C (c : ℝ) := by
  simp [toR, CompPoly.CPolynomial.ringEquiv_apply, CompPoly.CPolynomial.C_toPoly]

theorem toR_injective : Function.Injective toR := fun _ _ hpq =>
  (CompPoly.CPolynomial.ringEquiv (R := ℚ)).injective (Polynomial.map_injective _ (algebraMap ℚ ℝ).injective hpq)

theorem toRd_add (d : ℚ) (u v : QPoly) : toRd d (u + v) = toRd d u + toRd d v := by
  simp only [toRd, Prod.fst_add, Prod.snd_add, map_add]; ring

theorem toRd_neg (d : ℚ) (u : QPoly) : toRd d (-u) = -toRd d u := by
  simp only [toRd, Prod.fst_neg, Prod.snd_neg, map_neg]; ring

theorem toRd_sub (d : ℚ) (u v : QPoly) : toRd d (u - v) = toRd d u - toRd d v := by
  simp only [toRd, Prod.fst_sub, Prod.snd_sub, map_sub]; ring

theorem toRd_mul {d : ℚ} (hd : 0 ≤ d) (u v : QPoly) : toRd d (qmul d u v) = toRd d u * toRd d v := by
  have hs : Polynomial.C (Real.sqrt d) * Polynomial.C (Real.sqrt d) = Polynomial.C (d : ℝ) := by
    rw [← Polynomial.C_mul, Real.mul_self_sqrt (by exact_mod_cast hd)]
  simp only [toRd, qmul, map_add, map_mul, toR_C]
  linear_combination (-(toR u.2 * toR v.2)) * hs

/-- A nonzero norm gives a nonzero image (the image times its conjugate is the norm's image). -/
theorem toRd_ne_zero {d : ℚ} (hd : 0 ≤ d) {u : QPoly} (h : qnorm d u ≠ 0) : toRd d u ≠ 0 := by
  intro h0
  apply h
  apply toR_injective
  have hs : Polynomial.C (Real.sqrt d) * Polynomial.C (Real.sqrt d) = Polynomial.C (d : ℝ) := by
    rw [← Polynomial.C_mul, Real.mul_self_sqrt (by exact_mod_cast hd)]
  have hconj : toR (qnorm d u) = toRd d u * (toR u.1 - Polynomial.C (Real.sqrt d) * toR u.2) := by
    simp only [qnorm, toRd, map_sub, map_mul, toR_C]
    linear_combination (toR u.2 * toR u.2) * hs
  rw [hconj, h0, zero_mul, map_zero]

/-- **D-CWQ (certificate language).** A chain witness over `ℚ(√d)[x]`: R2's `ChainW` with pairs. -/
inductive ChainWQ where
  | div (P : QPoly)
  | swap (w : ChainWQ)
  | step (C D G P qa qb : QPoly) (w : ChainWQ)
  deriving DecidableEq

/-- **D-CCQ (checker).** The chain's arctangent arguments if `w` is a chain for `(A, B)` over `ℚ(√d)[x]`: every
condition compares products of pairs; the divisor's nonvanishing is its norm's. -/
def checkChainQ (d : ℚ) : QPoly → QPoly → ChainWQ → Option (List QPoly)
  | A, B, .div P => if qnorm d B ≠ 0 ∧ A = qmul d P B then some [P] else none
  | A, B, .swap w => checkChainQ d (-B) A w
  | A, B, .step C D G P qa qb w =>
    if qnorm d G ≠ 0 ∧ A = qmul d G qa ∧ B = qmul d G qb ∧ qmul d B D - qmul d A C = G ∧
        qmul d A D + qmul d B C = qmul d P G then
      (checkChainQ d D C w).map (P :: ·)
    else none

/-- **R2Q-C (soundness of the chain checker).** -/
theorem checkChainQ_sound {d : ℚ} (hd : 0 ≤ d) {A B : QPoly} {w : ChainWQ} {Ps : List QPoly}
    (h : checkChainQ d A B w = some Ps) : RiobooChain (toRd d A) (toRd d B) (Ps.map (toRd d)) := by
  induction w generalizing A B Ps with
  | div P =>
    simp only [checkChainQ] at h
    split_ifs at h with hc
    cases h
    exact RiobooChain.div (toRd_ne_zero hd hc.1) (by rw [hc.2, toRd_mul hd])
  | swap w ih =>
    simp only [checkChainQ] at h
    exact RiobooChain.swap (by simpa [toRd_neg] using ih h)
  | step C D G P qa qb w ih =>
    simp only [checkChainQ] at h
    split_ifs at h with hc
    obtain ⟨Ps', hPs', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hG, hA, hB, hbez, hP⟩ := hc
    refine RiobooChain.step (C := toRd d C) (D := toRd d D) (G := toRd d G) (toRd_ne_zero hd hG)
      ⟨toRd d qa, by rw [hA, toRd_mul hd]⟩ ⟨toRd d qb, by rw [hB, toRd_mul hd]⟩
      (by rw [← toRd_mul hd, ← toRd_mul hd, ← toRd_sub, hbez])
      (by rw [← toRd_mul hd, ← toRd_mul hd, ← toRd_add, hP, toRd_mul hd]) (ih hPs')

/-! ## Part 2 (Q1): the roots, in `ℚ(√−d)` -/

/-- Pairs `(a, b) ↦ a + b√d·i`: product (`(√d·i)² = −d`). -/
def dmul (d : ℚ) (u v : ℚ × ℚ) : ℚ × ℚ := (u.1 * v.1 - d * (u.2 * v.2), u.1 * v.2 + u.2 * v.1)

def dpow (d : ℚ) (u : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | k + 1 => dmul d (dpow d u k) u

/-- `R(a + b√d·i)`, exactly. -/
def dEval (d : ℚ) (R : Poly ℚ) (u : ℚ × ℚ) : ℚ × ℚ :=
  ((List.range (R.natDegree + 1)).map fun k => (R.coeff k * (dpow d u k).1, R.coeff k * (dpow d u k).2)).foldr
    (fun a b => (a.1 + b.1, a.2 + b.2)) (0, 0)

/-- **D-QC.** The complex number of a pair: `a + b√d·i`. -/
noncomputable def toCd (d : ℚ) (u : ℚ × ℚ) : ℂ := (u.1 : ℂ) + (u.2 : ℂ) * (Real.sqrt d : ℂ) * Complex.I

theorem toCd_dmul {d : ℚ} (hd : 0 ≤ d) (u v : ℚ × ℚ) : toCd d (dmul d u v) = toCd d u * toCd d v := by
  have hs : ((Real.sqrt d : ℝ) : ℂ) * (Real.sqrt d : ℂ) = (d : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by exact_mod_cast hd)]; push_cast; rfl
  simp only [toCd, dmul]; push_cast
  linear_combination (-((u.2 : ℂ) * v.2 * Complex.I ^ 2)) * hs - ((u.2 : ℂ) * v.2 * d) * Complex.I_sq

theorem toCd_dpow {d : ℚ} (hd : 0 ≤ d) (u : ℚ × ℚ) (k : ℕ) : toCd d (dpow d u k) = toCd d u ^ k := by
  induction k with
  | zero => simp [dpow, toCd]
  | succ k ih => rw [dpow, toCd_dmul hd, ih, pow_succ]

theorem toCd_injective {d : ℚ} (hd : 0 < d) : Function.Injective (toCd d) := by
  intro u v h
  have hs : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [toCd] at h1 h2
  rcases h2 with h2 | h2
  · exact Prod.ext h1 h2
  · exact absurd h2 hs.ne'

theorem toCd_foldr (d : ℚ) (l : List (ℚ × ℚ)) :
    toCd d (l.foldr (fun a b => (a.1 + b.1, a.2 + b.2)) (0, 0)) = (l.map (toCd d)).sum := by
  induction l with
  | nil => simp [toCd]
  | cons a l ih => rw [List.foldr_cons, List.map_cons, List.sum_cons, ← ih]; simp only [toCd]; push_cast; ring

theorem toCd_dEval {d : ℚ} (hd : 0 ≤ d) (R : Poly ℚ) (u : ℚ × ℚ) :
    toCd d (dEval d R u) = ((CompPoly.CPolynomial.toPoly R).map (algebraMap ℚ ℂ)).eval (toCd d u) := by
  rw [dEval, toCd_foldr, Polynomial.eval_eq_sum_range' (n := R.natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (by rw [CompPoly.CPolynomial.natDegree_toPoly]; omega)),
    List.map_map, list_range_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, Polynomial.coeff_map]
  rw [← toCd_dpow hd, CompPoly.CPolynomial.coeff_toPoly]
  simp only [toCd, eq_ratCast]
  push_cast; ring

/-- **D-RTQ (checker).** `d > 0`, and the listed pairs are distinct roots of `R` in `ℚ(√−d)`, as many as `deg R`. -/
def checkRootsQ (d : ℚ) (R : Poly ℚ) (rts : List (ℚ × ℚ)) : Bool :=
  decide (0 < d) && decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => dEval d R u == (0, 0)

/-- **R2Q-R (soundness of the root checker).** The listed pairs are exactly `R`'s complex roots. -/
theorem checkRootsQ_sound {n : ℕ} (rs : RootSumX n) {d : ℚ} {rts : List (ℚ × ℚ)}
    (h : checkRootsQ d rs.R rts = true) : 0 < d ∧ rootsC rs = (rts.map (toCd d)).toFinset := by
  classical
  simp only [checkRootsQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hd, hnd⟩, hlen⟩, hroot⟩ := h
  refine ⟨hd, ?_⟩
  set P := (CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ) with hP
  have hdeg : P.natDegree ≤ rs.R.natDegree := by
    rw [hP]; exact (Polynomial.natDegree_map_le).trans (by rw [CompPoly.CPolynomial.natDegree_toPoly])
  have hcard : (rootsC rs).card ≤ rs.R.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
  have hnd' : (rts.map (toCd d)).Nodup := (List.nodup_map_iff (toCd_injective hd)).2 hnd
  have hP0 : rts ≠ [] → P ≠ 0 := by
    intro hne h0
    have hR : CompPoly.CPolynomial.toPoly rs.R = 0 :=
      Polynomial.map_injective _ (algebraMap ℚ ℂ).injective (by rw [← hP, h0, Polynomial.map_zero])
    have : rs.R.natDegree = 0 := by rw [CompPoly.CPolynomial.natDegree_toPoly, hR, Polynomial.natDegree_zero]
    rw [this] at hlen
    exact hne (List.length_eq_zero_iff.1 hlen)
  by_cases hne : rts = []
  · subst hne
    simp only [List.length_nil] at hlen
    rw [← hlen] at hcard
    simpa using Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
  have hP0' := hP0 hne
  have hsub : (rts.map (toCd d)).toFinset ⊆ rootsC rs := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    simp only [rootsC, Multiset.mem_toFinset]
    refine (Polynomial.mem_roots').2 ⟨hP0', ?_⟩
    rw [Polynomial.IsRoot, ← hP, ← toCd_dEval hd.le, hroot u hu]
    simp [toCd]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [List.toFinset_card_of_nodup hnd', List.length_map, hlen]
  exact hcard

/-! ## Part 3 (Q3): the interval certificate, its checker, and the definite integral it gives -/

/-- `Σₖ Re((a + b√d·i)ᵏ)·qₖ` and `Σₖ (Im/√d)((a + b√d·i)ᵏ)·qₖ`: `S(a + b√d·i, x) = A + i·√d·B′` for `S = Σ qₖ·Zᵏ`. -/
def partAQ (d : ℚ) (qs : List (Poly ℚ)) (r : ℚ × ℚ) : Poly ℚ :=
  ((List.range qs.length).map fun k => CompPoly.CPolynomial.C (dpow d r k).1 * qs.getD k 0).sum

def partBQ (d : ℚ) (qs : List (Poly ℚ)) (r : ℚ × ℚ) : Poly ℚ :=
  ((List.range qs.length).map fun k => CompPoly.CPolynomial.C (dpow d r k).2 * qs.getD k 0).sum

/-- **D-RWQ (certificate language).** A root sum's witnesses over `ℚ(√−d)`: as R2's `RootW`, with roots in
`ℚ(√−d)` and chains over `ℚ(√d)[x]`. -/
structure RootWQ where
  qs : List (Poly ℚ)
  roots : List (ℚ × ℚ)
  chains : List ChainWQ

/-- **D-RCQ (certificate language).** R2's `RiobooCert` with the field parameter `d` (roots `a + b√d·i`, chains over
`ℚ(√d)[x]`). -/
structure RiobooCertQ where
  d : ℚ
  gen : Option ℕ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWQ
  l : ℚ
  u : ℚ
  pts : List ℚ
  prec : ℕ

/-- The polynomials (in `θ`) that must not vanish: `v`'s denominator, each log argument's numerator and denominator,
and for each root `A² + d·B′²` (non-real) or `A` (real). -/
def nonzeroPolysQ (d : ℚ) (v : Poly ℚ × Poly ℚ) (logs : List (Poly ℚ × Poly ℚ)) (rootW : List RootWQ) :
    List (Poly ℚ) :=
  [v.2] ++ logs.flatMap (fun w => [w.1, w.2]) ++
    rootW.flatMap fun w => w.roots.map fun r =>
      if r.2 = 0 then partAQ d w.qs r
      else partAQ d w.qs r * partAQ d w.qs r + CompPoly.CPolynomial.C d * (partBQ d w.qs r * partBQ d w.qs r)

/-- A root sum's witnesses checked against the run's root sum, at the generator `θ`. -/
def checkRootWQ {n : ℕ} (d : ℚ) (θ : Lvl n) (rs : RootSumX n) (w : RootWQ) : Bool :=
  w.qs.length == rs.S.natDegree + 1 &&
    (List.range w.qs.length).all (fun k => decide (rs.S.coeff k = polyIn θ (w.qs.getD k 0))) &&
    checkRootsQ d rs.R w.roots && w.chains.length == w.roots.length &&
    (w.roots.zip w.chains).all fun rc => rc.1.2 == 0 ||
      (checkChainQ d (partAQ d w.qs rc.1, 0) (0, partBQ d w.qs rc.1) rc.2).isSome

/-- **D-RKQ (checker, trust base).** R2's `checkRioboo` over `ℚ(√−d)`: the generator names a represented subterm; the
witnesses, read at the generator, equal the run's own elements; the roots and chains check; the subdivision covers
`[l, u]` with `l < a, b < u`; on every piece no listed polynomial vanishes at the generator's real value, and the
conditions of `e` and of the generator's expression hold. -/
def checkRiobooQ (e : Expr) {n : ℕ} (vals : List (ℕ × Lvl n)) {T : Tower n} {f : Lvl n}
    (c : TowerIntegralCert T f) (cert : RiobooCertQ) (a b : ℚ) : Bool :=
  let θ := genElt vals cert.gen
  let s := genExpr e vals cert.gen
  checkGen e vals cert.gen &&
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d θ p.1 p.2) &&
  decide (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) &&
  checkSubdiv cert.pts cert.l cert.u &&
  (pairs cert.pts).all (fun p =>
    let I := Inclusion.Interval.Icc (Risch.Interval.dDown p.1 cert.prec) (Risch.Interval.dUp p.2 cert.prec)
    (nonzeroPolysQ cert.d cert.v cert.logs cert.rootW).all (fun q => noRootOn cert.prec q s p.1 p.2) &&
    e.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec I cd) &&
    s.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec I cd))

/-! ### Lemmas for R2Q-I -/

/-- The facts an accepted certificate gives, unpacked. -/
theorem checkRiobooQ_spec {e : Expr} {n : ℕ} {vals : List (ℕ × Lvl n)} {T : Tower n} {f : Lvl n}
    {c : TowerIntegralCert T f} {cert : RiobooCertQ} {a b : ℚ} (hk : checkRiobooQ e vals c cert a b = true) :
    checkGen e vals cert.gen = true ∧
    c.v = polyIn (genElt vals cert.gen) cert.v.1 / polyIn (genElt vals cert.gen) cert.v.2 ∧
    c.logs.length = cert.logs.length ∧
    (∀ p ∈ c.logs.zip cert.logs,
      p.1.2 = polyIn (genElt vals cert.gen) p.2.1 / polyIn (genElt vals cert.gen) p.2.2) ∧
    c.roots.length = cert.rootW.length ∧
    (∀ p ∈ c.roots.zip cert.rootW, checkRootWQ cert.d (genElt vals cert.gen) p.1 p.2 = true) ∧
    (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) ∧
    (∀ t : ℝ, (cert.l : ℝ) ≤ t → t ≤ cert.u →
      (∀ q ∈ nonzeroPolysQ cert.d cert.v cert.logs cert.rootW, evalR q (realValAt t (genExpr e vals cert.gen)) ≠ 0) ∧
      (∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ ∀ cd ∈ (genExpr e vals cert.gen).conditions, cd.RealHoldsAt t) := by
  simp only [checkRiobooQ, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hg, hv⟩, hll⟩, hlog⟩, hrl⟩, hroot⟩, hab⟩, hsub⟩, hall⟩ := hk
  refine ⟨hg, hv, hll, hlog, hrl, hroot, hab, fun t ht1 ht2 => ?_⟩
  simp only [checkSubdiv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hsub
  obtain ⟨⟨hh, hl⟩, hs⟩ := hsub
  have hlu : cert.l < cert.u := hab.1.trans hab.2.1
  obtain ⟨p, hp, hp1, hp2⟩ := pairs_cover cert.pts cert.l cert.u hh hl hs t ht1 ht2 hlu
  obtain ⟨⟨hnz, hcd⟩, hgd⟩ := hall p hp
  exact ⟨fun q hq => noRootOn_sound (hnz q hq) hp1 hp2,
    fun cd hcd' => Risch.Interval.checkRealAt_sound (mem_Icc_du hp1 hp2) (hcd cd hcd'),
    fun cd hcd' => Risch.Interval.checkRealAt_sound (mem_Icc_du hp1 hp2) (hgd cd hcd')⟩

/-- **The expansion over `ℚ(√−d)`.** `Σₖ qₖ(t)·(a + b√d·i)ᵏ = A(t) + i·√d·B′(t)`. -/
theorem sum_gaussQ {d : ℚ} (hd : 0 ≤ d) (qs : List (Poly ℚ)) (r : ℚ × ℚ) (t : ℝ) :
    ((List.range qs.length).map fun k => (evalR (qs.getD k 0) t : ℂ) * toCd d r ^ k).sum =
      (evalR (partAQ d qs r) t : ℂ) + (evalR (partBQ d qs r) t : ℂ) * (Real.sqrt d : ℂ) * Complex.I := by
  rw [partAQ, partBQ, evalR_sum, evalR_sum, List.map_map, List.map_map, list_range_sum, list_range_sum'
    (R := ℝ), list_range_sum' (R := ℝ)]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, evalR_C_mul]
  rw [← toCd_dpow hd]
  simp only [toCd]
  push_cast; ring

theorem dpow_real (d a : ℚ) (k : ℕ) : (dpow d (a, 0) k).2 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dpow, dmul, ih]

theorem partBQ_real (d : ℚ) (qs : List (Poly ℚ)) (a : ℚ) (t : ℝ) : evalR (partBQ d qs (a, 0)) t = 0 := by
  rw [partBQ, evalR_sum, List.map_map]
  refine List.sum_eq_zero fun x hx => ?_
  simp only [List.mem_map, List.mem_range, Function.comp_apply] at hx
  obtain ⟨k, -, rfl⟩ := hx
  rw [evalR_C_mul, dpow_real]; simp

theorem mem_nonzeroQ_v (d : ℚ) (v : Poly ℚ × Poly ℚ) (logs : List (Poly ℚ × Poly ℚ)) (rootW : List RootWQ) :
    v.2 ∈ nonzeroPolysQ d v logs rootW := by simp [nonzeroPolysQ]

theorem mem_nonzeroQ_log {d : ℚ} {v : Poly ℚ × Poly ℚ} {logs : List (Poly ℚ × Poly ℚ)} {rootW : List RootWQ}
    {w : Poly ℚ × Poly ℚ} (hw : w ∈ logs) :
    w.1 ∈ nonzeroPolysQ d v logs rootW ∧ w.2 ∈ nonzeroPolysQ d v logs rootW := by
  constructor <;>
  · simp only [nonzeroPolysQ, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨w, hw, by simp⟩)

theorem mem_nonzeroQ_root {d : ℚ} {v : Poly ℚ × Poly ℚ} {logs : List (Poly ℚ × Poly ℚ)} {rootW : List RootWQ}
    {w : RootWQ} (hw : w ∈ rootW) {r : ℚ × ℚ} (hr : r ∈ w.roots) :
    (if r.2 = 0 then partAQ d w.qs r
      else partAQ d w.qs r * partAQ d w.qs r + CompPoly.CPolynomial.C d * (partBQ d w.qs r * partBQ d w.qs r)) ∈
      nonzeroPolysQ d v logs rootW := by
  simp only [nonzeroPolysQ, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨w, hw, r, hr, rfl⟩

/-- `S(α) = A + i·√d·B′` is nonzero where the certificate's polynomial for `α` is. -/
theorem sval_ne_zero {d : ℚ} (hd : 0 < d) {qs : List (Poly ℚ)} {r : ℚ × ℚ} {x : ℝ}
    (h : evalR (if r.2 = 0 then partAQ d qs r
      else partAQ d qs r * partAQ d qs r + CompPoly.CPolynomial.C d * (partBQ d qs r * partBQ d qs r)) x ≠ 0) :
    (evalR (partAQ d qs r) x : ℂ) + (evalR (partBQ d qs r) x : ℂ) * (Real.sqrt d : ℂ) * Complex.I ≠ 0 := by
  intro h0
  have h1 := congrArg Complex.re h0
  have h2 := congrArg Complex.im h0
  simp at h1 h2
  have hs : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast hd)
  have hB : evalR (partBQ d qs r) x = 0 := by
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd h2 hs.ne'
  split_ifs at h with hr0
  · exact h h1
  · apply h
    simp only [evalR, map_add, map_mul, Polynomial.eval_add, Polynomial.eval_mul, toR_C, Polynomial.eval_C] at h ⊢
    simp only [evalR] at h1 hB
    rw [h1, hB]; ring

/-- The representative of `v`. -/
noncomputable def vFnQ (cert : RiobooCertQ) (g : ℝ → ℝ) (t : ℝ) : ℂ :=
  ((evalR cert.v.1 (g t) / evalR cert.v.2 (g t) : ℝ) : ℂ)

open Classical in
noncomputable def uFnQ {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQ)
    (g : ℝ → ℝ) (u : Lvl n) (t : ℝ) : ℂ :=
  match (c.logs.zip cert.logs).find? (fun p => decide (p.1.2 = u)) with
  | some p => ((evalR p.2.1 (g t) / evalR p.2.2 (g t) : ℝ) : ℂ)
  | none => 0

open Classical in
noncomputable def rootWOfQ {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQ)
    (rs : RootSumX n) : Option RootWQ :=
  ((c.roots.zip cert.rootW).find? (fun p => decide (p.1 = rs))).map (·.2)

noncomputable def sFnQ {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQ)
    (g : ℝ → ℝ) (rs : RootSumX n) (α : ℂ) (t : ℝ) : ℂ :=
  match rootWOfQ c cert rs with
  | some w => ((List.range w.qs.length).map fun k => (evalR (w.qs.getD k 0) (g t) : ℂ) * α ^ k).sum
  | none => 0

open Classical in
/-- The chain's arctangent arguments for `α` (looked up), as real polynomials (`√d` read in `ℝ`). -/
noncomputable def psOfQ {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQ)
    (rs : RootSumX n) (α : ℂ) : List ℝ[X] :=
  match rootWOfQ c cert rs with
  | some w =>
    match (w.roots.zip w.chains).find? (fun rc => decide (toCd cert.d rc.1 = α)) with
    | some rc =>
      ((checkChainQ cert.d (partAQ cert.d w.qs rc.1, 0) (0, partBQ cert.d w.qs rc.1) rc.2).getD []).map
        (toRd cert.d)
    | none => []
  | none => []

/-- **The data of R2Q-I and R2Q-L.** The unpacked checks of a certificate over `ℚ(√−d)`, on an open preconnected
`J` where the listed polynomials do not vanish and the conditions hold, give R-F′'s hypotheses: the run's maps, the
certificate's real representatives of `v`, the log arguments and the root-sum terms, and the checked chains. -/
theorem definiteQ_data (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQ)
    (hgen : checkGen e o.vals cert.gen = true)
    (hv : c.v = polyIn (genElt o.vals cert.gen) cert.v.1 / polyIn (genElt o.vals cert.gen) cert.v.2)
    (hll : c.logs.length = cert.logs.length)
    (hlog : ∀ p ∈ c.logs.zip cert.logs,
      p.1.2 = polyIn (genElt o.vals cert.gen) p.2.1 / polyIn (genElt o.vals cert.gen) p.2.2)
    (hrl : c.roots.length = cert.rootW.length)
    (hroot : ∀ p ∈ c.roots.zip cert.rootW, checkRootWQ cert.d (genElt o.vals cert.gen) p.1 p.2 = true)
    {J : Set ℝ}
    (hJ : ∀ t ∈ J,
      (∀ q ∈ nonzeroPolysQ cert.d cert.v cert.logs cert.rootW, evalR q (realValAt t (genExpr e o.vals cert.gen)) ≠ 0) ∧
      (∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ ∀ cd ∈ (genExpr e o.vals cert.gen).conditions, cd.RealHoldsAt t)
:
    ∃ (φ : ∀ s : ℝ, s ∈ J → (Lvl o.n →+* M (s : ℂ)))
      (_ : ∀ s (hs : s ∈ J), IsRep e.subterms o.T o.vals (cSDom s).toExpLog (X (s : ℂ)) (φ s hs))
      (_ : ∀ s (hs : s ∈ J), φ s hs o.top = e.eval (cSDom s).toExpLog (X (s : ℂ)))
      (A B : RootSumX o.n → ℂ → ℝ[X]),
      RealRep (J \ ∅) (fun s hs => φ s hs.1 c.v) (vFnQ cert (gFn e o.vals cert.gen)) ∧
      (∀ cu ∈ c.logs, RealRep (J \ ∅) (fun s hs => φ s hs.1 cu.2) (uFnQ c cert (gFn e o.vals cert.gen) cu.2)) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
        RealRep (J \ ∅) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (sFnQ c cert (gFn e o.vals cert.gen) rs α)) ∧
      (∀ cu ∈ c.logs, ∀ s ∈ J \ ∅, uFnQ c cert (gFn e o.vals cert.gen) cu.2 s ≠ 0) ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ ∅, sFnQ c cert (gFn e o.vals cert.gen) rs α s ≠ 0) ∧
      ContinuousOn (gFn e o.vals cert.gen) J ∧
      (∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 → RiobooChain (A rs α) (B rs α) (psOfQ c cert rs α) ∧
        ∀ s ∈ J \ ∅, sFnQ c cert (gFn e o.vals cert.gen) rs α s =
          (((A rs α).eval (gFn e o.vals cert.gen s) : ℝ) : ℂ) +
            (((B rs α).eval (gFn e o.vals cert.gen s) : ℝ) : ℂ) * Complex.I) := by
  classical
  set g := gFn e o.vals cert.gen with hgdef
  set θ := genElt o.vals cert.gen with hθdef
  set d := cert.d with hddef
  have hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => (hJ s hs).2.1
  have hcondg : ∀ s ∈ J, ∀ cd ∈ (genExpr e o.vals cert.gen).conditions, cd.RealHoldsAt s :=
    fun s hs => (hJ s hs).2.2
  have hnz : ∀ s ∈ J, ∀ q ∈ nonzeroPolysQ d cert.v cert.logs cert.rootW, evalR q (g s) ≠ 0 :=
    fun s hs => (hJ s hs).1
  choose φ hφ using fun s (hs : s ∈ J) => (integral_germ_real e rc o h c hc hr s (hcond s hs)).2.1
  have hGex : ∀ s (hs : s ∈ J), ∃ G : ℂ → ℂ, ∃ hG : AnalyticAt ℂ G s,
      φ s hs θ = mk (s : ℂ) G hG.meromorphicAt ∧ ∀ᶠ t : ℝ in 𝓝 s, G t = (g t : ℂ) := fun s hs =>
    gen_germ hgen (hcond s hs) (hcondg s hs) (φ s hs) (hφ s hs).1
  choose G hG hθ hGg using hGex
  have hGs : ∀ s (hs : s ∈ J), G s hs s = (g s : ℂ) := fun s hs => (hGg s hs).self_of_nhds
  have hgc : ContinuousOn g J := fun s hs => by
    have hc : ContinuousAt (fun t : ℝ => (G s hs t).re) s :=
      Complex.continuous_re.continuousAt.comp ((hG s hs).continuousAt.comp Complex.continuous_ofReal.continuousAt)
    refine (hc.congr ?_).continuousWithinAt
    filter_upwards [hGg s hs] with t ht
    rw [ht]; simp
  have hW : ∀ rs ∈ c.roots, ∃ w, rootWOfQ c cert rs = some w ∧ w ∈ cert.rootW ∧ checkRootWQ d θ rs w = true := by
    intro rs hrs
    obtain ⟨p, hfind, hp, hp1⟩ := find_zip c.roots cert.rootW hrl (fun r => r = rs) hrs rfl
    refine ⟨p.2, by simp [rootWOfQ, hfind], (List.of_mem_zip hp).2, ?_⟩
    have := hroot p hp
    rwa [hp1] at this
  have hRW : ∀ {rs : RootSumX o.n} {w : RootWQ}, checkRootWQ d θ rs w = true →
      w.qs.length = rs.S.natDegree + 1 ∧ (∀ k < w.qs.length, rs.S.coeff k = polyIn θ (w.qs.getD k 0)) ∧
      checkRootsQ d rs.R w.roots = true ∧ w.chains.length = w.roots.length ∧
      ∀ rc ∈ w.roots.zip w.chains, rc.1.2 = 0 ∨
        (checkChainQ d (partAQ d w.qs rc.1, 0) (0, partBQ d w.qs rc.1) rc.2).isSome := by
    intro rs w hw
    simp only [checkRootWQ, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
      List.mem_range, Bool.or_eq_true] at hw
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
    exact ⟨h1, h2, h3, h4, h5⟩
  let Af : RootSumX o.n → ℂ → ℝ[X] := fun rs α =>
    match rootWOfQ c cert rs with
    | some w => match (w.roots.zip w.chains).find? (fun rc => decide (toCd d rc.1 = α)) with
      | some rc => toRd d (partAQ d w.qs rc.1, 0)
      | none => 0
    | none => 0
  let Bf : RootSumX o.n → ℂ → ℝ[X] := fun rs α =>
    match rootWOfQ c cert rs with
    | some w => match (w.roots.zip w.chains).find? (fun rc => decide (toCd d rc.1 = α)) with
      | some rc => toRd d (0, partBQ d w.qs rc.1)
      | none => 0
    | none => 0
  have hSab : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, 0 < d ∧ ∃ w r, rootWOfQ c cert rs = some w ∧ w ∈ cert.rootW ∧
      r ∈ w.roots ∧ toCd d r = α ∧ ∀ s : ℝ, sFnQ c cert g rs α s =
        (evalR (partAQ d w.qs r) (g s) : ℂ) + (evalR (partBQ d w.qs r) (g s) : ℂ) * (Real.sqrt d : ℂ) * Complex.I := by
    intro rs hrs α hα
    obtain ⟨w, hw, hwm, hck⟩ := hW rs hrs
    obtain ⟨-, -, hroots, -, -⟩ := hRW hck
    obtain ⟨hd, heq⟩ := checkRootsQ_sound rs hroots
    rw [heq] at hα
    simp only [List.mem_toFinset, List.mem_map] at hα
    obtain ⟨r, hr, rfl⟩ := hα
    exact ⟨hd, w, r, hw, hwm, hr, rfl, fun s => by simp only [sFnQ, hw]; exact sum_gaussQ hd.le w.qs r (g s)⟩
  have hV : RealRep (J \ ∅) (fun s hs => φ s hs.1 c.v) (vFnQ cert g) := by
    intro t ht
    have htJ : t ∈ J := Set.sdiff_subset ht
    have h2 : evalC cert.v.2 (G t htJ t) ≠ 0 := by
      rw [hGs, evalC_ofReal]; exact_mod_cast hnz t htJ _ (mem_nonzeroQ_v _ _ _ _)
    obtain ⟨hga, eg⟩ := quot_germ (φ t htJ) (hG t htJ) (hθ t htJ) cert.v.1 cert.v.2 h2
    refine ⟨_, hga, by rw [hv]; exact eg, ?_⟩
    filter_upwards [hGg t htJ] with s hs
    simp only [vFnQ, hs, evalC_ofReal]; push_cast; rfl
  have hlogW : ∀ cu ∈ c.logs, ∃ w, (c.logs.zip cert.logs).find? (fun p => decide (p.1.2 = cu.2)) = some w ∧
      w.2 ∈ cert.logs ∧ cu.2 = polyIn θ w.2.1 / polyIn θ w.2.2 := by
    intro cu hcu
    obtain ⟨p, hfind, hp, hp1⟩ := find_zip c.logs cert.logs hll (fun cu' => cu'.2 = cu.2) hcu rfl
    exact ⟨p, hfind, (List.of_mem_zip hp).2, by rw [← hp1]; exact hlog p hp⟩
  have hU : ∀ cu ∈ c.logs, RealRep (J \ ∅) (fun s hs => φ s hs.1 cu.2) (uFnQ c cert g cu.2) := by
    intro cu hcu t ht
    have htJ : t ∈ J := Set.sdiff_subset ht
    obtain ⟨w, hfind, hwm, hw⟩ := hlogW cu hcu
    have h2 : evalC w.2.2 (G t htJ t) ≠ 0 := by
      rw [hGs, evalC_ofReal]; exact_mod_cast hnz t htJ _ (mem_nonzeroQ_log hwm).2
    obtain ⟨hga, eg⟩ := quot_germ (φ t htJ) (hG t htJ) (hθ t htJ) w.2.1 w.2.2 h2
    refine ⟨_, hga, by rw [hw]; exact eg, ?_⟩
    filter_upwards [hGg t htJ] with s hs
    simp only [uFnQ, hfind, hs, evalC_ofReal]; push_cast; rfl
  have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ ∅, uFnQ c cert g cu.2 s ≠ 0 := by
    intro cu hcu s hs
    have hsJ : s ∈ J := Set.sdiff_subset hs
    obtain ⟨w, hfind, hwm, -⟩ := hlogW cu hcu
    simp only [uFnQ, hfind]
    exact_mod_cast div_ne_zero (hnz s hsJ _ (mem_nonzeroQ_log hwm).1) (hnz s hsJ _ (mem_nonzeroQ_log hwm).2)
  have hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ ∅) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (sFnQ c cert g rs α) := by
    intro rs hrs α _ t ht
    have htJ : t ∈ J := Set.sdiff_subset ht
    obtain ⟨w, hw, -, hck⟩ := hW rs hrs
    obtain ⟨hlen, hcoef, -, -, -⟩ := hRW hck
    have hA : ∀ k, AnalyticAt ℂ (fun z => evalC (w.qs.getD k 0) (G t htJ z) * α ^ k) (t : ℂ) := fun k =>
      (((Polynomial.differentiable _).analyticAt _).comp (hG t htJ)).mul analyticAt_const
    have hSA : AnalyticAt ℂ (fun z => ∑ k ∈ Finset.range w.qs.length, evalC (w.qs.getD k 0) (G t htJ z) * α ^ k)
        (t : ℂ) := Finset.analyticAt_fun_sum _ fun k _ => hA k
    refine ⟨_, hSA, ?_, ?_⟩
    · show rootArg (t : ℂ) (φ t htJ) rs α = _
      rw [rootArg_coeffs, ← hlen, ← mk_finset_sum _ _ hA hSA]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hcoef k (Finset.mem_range.1 hk)]
      obtain ⟨hga, hge⟩ := polyIn_germ (φ t htJ) (hG t htJ) (hθ t htJ) (w.qs.getD k 0)
      rw [hge, ← map_pow]
      show _ = mk (t : ℂ) _ ((hA k).meromorphicAt)
      rw [show algebraMap ℂ (M (t : ℂ)) (α ^ k) = mk (t : ℂ) (fun _ => α ^ k) (MeromorphicAt.const _ _) from rfl,
        mk_mul]
      rfl
    · filter_upwards [hGg t htJ] with s hs
      simp only [sFnQ, hw, list_range_sum, hs, evalC_ofReal]
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ ∅, sFnQ c cert g rs α s ≠ 0 := by
    intro rs hrs α hα s hs
    have hsJ : s ∈ J := Set.sdiff_subset hs
    obtain ⟨hd, w, r, -, hwm, hr, -, hSe⟩ := hSab rs hrs α hα
    rw [hSe]
    exact sval_ne_zero hd (hnz s hsJ _ (mem_nonzeroQ_root hwm hr))
  have hch : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
      RiobooChain (Af rs α) (Bf rs α) (psOfQ c cert rs α) ∧
        ∀ s ∈ J \ ∅, sFnQ c cert g rs α s =
          (((Af rs α).eval (g s) : ℝ) : ℂ) + (((Bf rs α).eval (g s) : ℝ) : ℂ) * Complex.I := by
    intro rs hrs α hα him
    obtain ⟨hd, w, r, hw, -, hr, hrα, hSe⟩ := hSab rs hrs α hα
    obtain ⟨w', hw', -, hck⟩ := hW rs hrs
    rw [hw] at hw'; cases hw'
    obtain ⟨-, -, -, hcl, hchains⟩ := hRW hck
    obtain ⟨rc, hfind, hrc, hrc1⟩ := find_zip w.roots w.chains hcl.symm (fun r' => toCd d r' = α) hr hrα
    have hrc1' : rc.1 = r := toCd_injective hd (hrc1.trans hrα.symm)
    rcases hchains rc hrc with h0 | hsome
    · exfalso; apply him; rw [← hrα, ← hrc1', toCd]; simp [h0]
    obtain ⟨Ps', hPs'⟩ := Option.isSome_iff_exists.1 hsome
    have hA : Af rs α = toRd d (partAQ d w.qs rc.1, 0) := by simp only [Af, hw, hfind]
    have hB : Bf rs α = toRd d (0, partBQ d w.qs rc.1) := by simp only [Bf, hw, hfind]
    have hP : psOfQ c cert rs α = Ps'.map (toRd d) := by
      simp only [psOfQ, ← hddef, hw, hfind, hPs', Option.getD_some]
    refine ⟨by rw [hA, hB, hP]; exact checkChainQ_sound hd.le hPs', fun s _ => ?_⟩
    rw [hSe s, hA, hB, hrc1']
    simp only [toRd, map_zero, mul_zero, add_zero, zero_add, Polynomial.eval_mul, Polynomial.eval_C]
    simp only [evalR]
    push_cast; ring
  exact ⟨φ, fun s hs => (hφ s hs).1, fun s hs => (hφ s hs).2, Af, Bf, hV, hU, hS, hU0, hS0, hgc, hch⟩

/-- **The core of R2Q-I and R2Q-L.** The unpacked checks of a certificate over `ℚ(√−d)`, on an open preconnected
`J` where the listed polynomials do not vanish and the conditions hold, give R-F′'s closed form on `J`. -/
theorem definiteQ_core (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQ)
    (hgen : checkGen e o.vals cert.gen = true)
    (hv : c.v = polyIn (genElt o.vals cert.gen) cert.v.1 / polyIn (genElt o.vals cert.gen) cert.v.2)
    (hll : c.logs.length = cert.logs.length)
    (hlog : ∀ p ∈ c.logs.zip cert.logs,
      p.1.2 = polyIn (genElt o.vals cert.gen) p.2.1 / polyIn (genElt o.vals cert.gen) p.2.2)
    (hrl : c.roots.length = cert.rootW.length)
    (hroot : ∀ p ∈ c.roots.zip cert.rootW, checkRootWQ cert.d (genElt o.vals cert.gen) p.1 p.2 = true)
    {J : Set ℝ} (hJo : IsOpen J) (hJc : IsPreconnected J)
    (hJ : ∀ t ∈ J,
      (∀ q ∈ nonzeroPolysQ cert.d cert.v cert.logs cert.rootW, evalR q (realValAt t (genExpr e o.vals cert.gen)) ≠ 0) ∧
      (∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ ∀ cd ∈ (genExpr e o.vals cert.gen).conditions, cd.RealHoldsAt t)
    {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J) :
    ∫ x in a..b, realValAt x e =
      realForm c (vFnQ cert (gFn e o.vals cert.gen)) (uFnQ c cert (gFn e o.vals cert.gen))
          (sFnQ c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfQ c cert rs α) (gFn e o.vals cert.gen x)) b -
        realForm c (vFnQ cert (gFn e o.vals cert.gen)) (uFnQ c cert (gFn e o.vals cert.gen))
          (sFnQ c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfQ c cert rs α) (gFn e o.vals cert.gen x)) a := by
  obtain ⟨φ, hφ1, hφ2, Af, Bf, hV, hU, hS, hU0, hS0, hgc, hch⟩ :=
    definiteQ_data e rc o h c hc hr cert hgen hv hll hlog hrl hroot hJ
  have hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => (hJ s hs).2.1
  exact realForm_rioboo_integral_comp e rc o h c hc hr J hJo hJc hcond φ hφ1 hφ2 ∅ (by simp)
    _ _ _ hV hU hS hU0 hS0 Af Bf (psOfQ c cert) _ hgc hch (a := a) (b := b) ⟨ha, id⟩ ⟨hb, id⟩ (by simp)

/-- **R2Q-I (the definite integral, checked, over `ℚ(√−d)`).** If `integrateExpr e` answers `integral` with
certificate `c` and the Rioboo certificate over `ℚ(√−d)` is accepted for `a`, `b`, then `∫_a^b realValAt · e` is the
real form with Rioboo's arguments `θ_α = −Σ arctan P(g t)` (`P` over `ℚ(√d)`, read in `ℝ[X]`), all read off the
certificate: a closed form. -/
theorem integrateExpr_definiteQ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQ) (a b : ℚ)
    (hk : checkRiobooQ e o.vals c cert a b = true) :
    ∫ x in (a : ℝ)..b, realValAt x e =
      realForm c (vFnQ cert (gFn e o.vals cert.gen)) (uFnQ c cert (gFn e o.vals cert.gen))
          (sFnQ c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfQ c cert rs α) (gFn e o.vals cert.gen x)) b -
        realForm c (vFnQ cert (gFn e o.vals cert.gen)) (uFnQ c cert (gFn e o.vals cert.gen))
          (sFnQ c cert (gFn e o.vals cert.gen)) (fun rs α x => -atanSum (psOfQ c cert rs α) (gFn e o.vals cert.gen x)) a := by
  obtain ⟨hgen, hv, hll, hlog, hrl, hroot, ⟨hla, hau, hlb, hbu⟩, hJ⟩ := checkRiobooQ_spec hk
  exact definiteQ_core e rc o h c hc hr cert hgen hv hll hlog hrl hroot isOpen_Ioo isPreconnected_Ioo
    (fun t ht => hJ t ht.1.le ht.2.le) ⟨by exact_mod_cast hla, by exact_mod_cast hau⟩
    ⟨by exact_mod_cast hlb, by exact_mod_cast hbu⟩

/-! ## Part 4 (Q4): the whole-line certificate -/

/-- **D-PW (certificate language).** A positivity witness on `ℝ`: `p = c + Σ wᵢ·sᵢ²` with `c > 0`, `wᵢ ≥ 0`. -/
structure PosW where
  c : ℚ
  sq : List (ℚ × Poly ℚ)

/-- **D-PC (checker).** The witness's identity and signs. -/
def checkPos (p : Poly ℚ) (w : PosW) : Bool :=
  decide (0 < w.c) && w.sq.all (fun x => decide (0 ≤ x.1)) &&
    decide (p = CompPoly.CPolynomial.C w.c + (w.sq.map fun x => CompPoly.CPolynomial.C x.1 * (x.2 * x.2)).sum)

/-- **R2Q-P (soundness).** An accepted witness: `p > 0` on all of `ℝ`. -/
theorem checkPos_sound {p : Poly ℚ} {w : PosW} (h : checkPos p w = true) (t : ℝ) : 0 < evalR p t := by
  simp only [checkPos, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hc, hw⟩, hp⟩ := h
  have hsplit : evalR p t = (w.c : ℝ) +
      ((w.sq.map fun x => CompPoly.CPolynomial.C x.1 * (x.2 * x.2)).map fun q => evalR q t).sum := by
    rw [hp, ← evalR_sum]; simp [evalR, toR_C]
  rw [hsplit, List.map_map]
  have hnn : 0 ≤ (w.sq.map ((fun q => evalR q t) ∘ fun x => CompPoly.CPolynomial.C x.1 * (x.2 * x.2))).sum :=
    List.sum_nonneg fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      simp only [Function.comp_apply, evalR_C_mul]
      simp only [evalR, map_mul, Polynomial.eval_mul]
      exact mul_nonneg (by exact_mod_cast hw x hx) (mul_self_nonneg _)
  have : (0 : ℝ) < w.c := by exact_mod_cast hc
  linarith

/-- **D-NW (certificate language).** Nonvanishing on `ℝ`: a positivity witness for `p` or (`neg`) for `−p`. -/
structure NzW where
  neg : Bool
  w : PosW

def checkNz (p : Poly ℚ) (w : NzW) : Bool := checkPos (if w.neg then -p else p) w.w

theorem checkNz_sound {p : Poly ℚ} {w : NzW} (h : checkNz p w = true) (t : ℝ) : evalR p t ≠ 0 := by
  have := checkPos_sound h t
  split_ifs at this
  · simp only [evalR, map_neg, Polynomial.eval_neg] at this; simp only [evalR]; linarith
  · exact this.ne'

/-- **D-PO (checker).** An expression read as a polynomial in `x`: `x`, rationals, `+`, `·`, `−`, natural powers;
`none` for anything else (inverses, `exp`, `log`, negative powers). -/
def polyOf : Expr → Option (Poly ℚ)
  | .x => some CompPoly.CPolynomial.X
  | .rat q => some (CompPoly.CPolynomial.C q)
  | .add a b => (polyOf a).bind fun p => (polyOf b).map fun q => p + q
  | .mul a b => (polyOf a).bind fun p => (polyOf b).map fun q => p * q
  | .neg a => (polyOf a).map fun p => -p
  | .zpow a k => if 0 ≤ k then (polyOf a).map fun p => p ^ k.toNat else none
  | .inv _ => none
  | .exp _ => none
  | .log _ => none

theorem toR_X : toR CompPoly.CPolynomial.X = Polynomial.X := by
  simp [toR, CompPoly.CPolynomial.ringEquiv_apply, CompPoly.CPolynomial.X_toPoly]

/-- **R2Q-O (soundness of the reader).** -/
theorem polyOf_sound : ∀ {a : Expr} {p : Poly ℚ}, polyOf a = some p → ∀ t, realValAt t a = evalR p t
  | .x, p, h, t => by simp only [polyOf, Option.some.injEq] at h; subst h; simp [realValAt, evalR, toR_X]
  | .rat q, p, h, t => by simp only [polyOf, Option.some.injEq] at h; subst h; simp [realValAt, evalR, toR_C]
  | .add a b, p, h, t => by
    simp only [polyOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    simp [realValAt, evalR, polyOf_sound ha t, polyOf_sound hb t]
  | .mul a b, p, h, t => by
    simp only [polyOf, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    simp [realValAt, evalR, polyOf_sound ha t, polyOf_sound hb t]
  | .neg a, p, h, t => by
    simp only [polyOf, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, rfl⟩ := h
    simp [realValAt, evalR, polyOf_sound ha t]
  | .zpow a k, p, h, t => by
    simp only [polyOf] at h
    split_ifs at h with hk
    obtain ⟨pa, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [realValAt, polyOf_sound ha t]
    simp only [evalR, map_pow, Polynomial.eval_pow]
    rw [← zpow_natCast, Int.toNat_of_nonneg hk]
  | .inv _, p, h, _ => by simp [polyOf] at h
  | .exp _, p, h, _ => by simp [polyOf] at h
  | .log _, p, h, _ => by simp [polyOf] at h

/-- **D-CL (checker).** A condition of `e` on all of `ℝ`, by the reader and a witness: `nonzero` by `checkNz`,
`logArg` by `checkPos`; `expArg` always holds. -/
def checkCondL (cd : Expr.Cond) (w : NzW) : Bool :=
  match cd with
  | .nonzero a => match polyOf a with
    | some p => checkNz p w
    | none => false
  | .logArg a => match polyOf a with
    | some p => !w.neg && checkPos p w.w
    | none => false
  | .expArg _ => true

theorem checkCondL_sound {cd : Expr.Cond} {w : NzW} (h : checkCondL cd w = true) (t : ℝ) : cd.RealHoldsAt t := by
  cases cd with
  | nonzero a =>
    simp only [checkCondL] at h
    split at h
    · next p hp =>
      show realValAt t a ≠ 0
      rw [polyOf_sound hp t]; exact checkNz_sound h t
    · cases h
  | logArg a =>
    simp only [checkCondL] at h
    split at h
    · next p hp =>
      simp only [Bool.and_eq_true] at h
      show 0 < realValAt t a
      rw [polyOf_sound hp t]; exact checkPos_sound h.2 t
    · cases h
  | expArg a => trivial

/-- **D-RCL (certificate language).** The whole-line certificate (generator `x`): the field parameter, `v`, the log
arguments and the root sums' witnesses as in `RiobooCertQ`; a nonvanishing witness per listed polynomial; a witness
per condition of `e`. -/
structure RiobooCertQL where
  d : ℚ
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootWQ
  nzW : List NzW
  condW : List NzW

/-- Its witnesses as an interval certificate with generator `x` (the interval fields unused). -/
def RiobooCertQL.toQ (cert : RiobooCertQL) : RiobooCertQ := ⟨cert.d, none, cert.v, cert.logs, cert.rootW, 0, 0, [], 0⟩

/-- **D-RKL (checker, trust base).** The witnesses, read at `x`, equal the run's elements; the roots and chains check;
every listed polynomial and every condition of `e` holds on all of `ℝ` by its witness. -/
def checkRiobooQL (e : Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCertQL) :
    Bool :=
  let θ := Lvl.x n
  let nz := nonzeroPolysQ cert.d cert.v cert.logs cert.rootW
  decide (c.v = polyIn θ cert.v.1 / polyIn θ cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyIn θ p.2.1 / polyIn θ p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootWQ cert.d θ p.1 p.2) &&
  nz.length == cert.nzW.length && (nz.zip cert.nzW).all (fun p => checkNz p.1 p.2) &&
  e.conditions.length == cert.condW.length && (e.conditions.zip cert.condW).all (fun p => checkCondL p.1 p.2)

/-- A list check on a zip of equal lengths covers every member of the first list. -/
theorem zip_all_left {α β : Type*} {l : List α} {l' : List β} (hl : l.length = l'.length) {P : α → β → Prop}
    (h : ∀ p ∈ l.zip l', P p.1 p.2) : ∀ x ∈ l, ∃ y, P x y := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  exact ⟨l'[i]'(hl ▸ hi), h (l[i], l'[i]'(hl ▸ hi)) (List.mem_iff_getElem.2 ⟨i, by simp [hi, hl ▸ hi], by simp⟩)⟩

/-- The facts an accepted whole-line certificate gives, unpacked. -/
theorem checkRiobooQL_spec {e : Expr} {n : ℕ} {T : Tower n} {f : Lvl n} {c : TowerIntegralCert T f}
    {cert : RiobooCertQL} (hk : checkRiobooQL e c cert = true) :
    c.v = polyIn (Lvl.x n) cert.v.1 / polyIn (Lvl.x n) cert.v.2 ∧ c.logs.length = cert.logs.length ∧
    (∀ p ∈ c.logs.zip cert.logs, p.1.2 = polyIn (Lvl.x n) p.2.1 / polyIn (Lvl.x n) p.2.2) ∧
    c.roots.length = cert.rootW.length ∧
    (∀ p ∈ c.roots.zip cert.rootW, checkRootWQ cert.d (Lvl.x n) p.1 p.2 = true) ∧
    (∀ t : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧
    ∀ t : ℝ, ∀ q ∈ nonzeroPolysQ cert.d cert.v cert.logs cert.rootW, evalR q t ≠ 0 := by
  simp only [checkRiobooQL, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hv, hll⟩, hlog⟩, hrl⟩, hroot⟩, hnl⟩, hnz⟩, hcl⟩, hcw⟩ := hk
  refine ⟨hv, hll, hlog, hrl, hroot, fun t cd hcd => ?_, fun t q hq => ?_⟩
  · obtain ⟨w, hw⟩ := zip_all_left hcl (P := fun cd w => checkCondL cd w = true) hcw cd hcd
    exact checkCondL_sound hw t
  · obtain ⟨w, hw⟩ := zip_all_left hnl (P := fun q w => checkNz q w = true) hnz q hq
    exact checkNz_sound hw t

/-- **R2Q-L (the whole line, checked).** If `integrateExpr e` answers `integral` and the whole-line certificate is
accepted, then `e`'s conditions hold on all of `ℝ`, and the real form `H` read off the certificate (Rioboo's
arguments `−Σ arctan P(t)`, `P` over `ℚ(√d)`) is an antiderivative of `realValAt · e` on all of `ℝ`: every
`∫_a^b` is `H b − H a`. -/
theorem integrateExpr_lineQ (e : Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCertQL)
    (hk : checkRiobooQL e c cert = true) :
    let H := realForm c (vFnQ cert.toQ id) (uFnQ c cert.toQ id) (sFnQ c cert.toQ id)
      (fun rs α x => -atanSum (psOfQ c cert.toQ rs α) x)
    (∀ t : ℝ, ∀ cd ∈ e.conditions, cd.RealHoldsAt t) ∧ (∀ a b : ℝ, ∫ x in a..b, realValAt x e = H b - H a) ∧
      ∀ t : ℝ, HasDerivAt H (realValAt t e) t := by
  intro H
  obtain ⟨hv, hll, hlog, hrl, hroot, hcond, hnzL⟩ := checkRiobooQL_spec hk
  have hg : gFn e o.vals cert.toQ.gen = id := funext fun t => rfl
  have hI : ∀ a b : ℝ, ∫ x in a..b, realValAt x e = H b - H a := by
    intro a b
    have := definiteQ_core e rc o h c hc hr cert.toQ rfl hv hll hlog hrl hroot isOpen_univ isPreconnected_univ
      (fun t _ => ⟨fun q hq => hnzL t q hq, hcond t, fun cd hcd => by simp [genExpr, RiobooCertQL.toQ, Expr.post, Expr.ins,
        Expr.conditions, Expr.subterms] at hcd⟩) (Set.mem_univ a) (Set.mem_univ b)
    rw [hg] at this
    exact this
  refine ⟨hcond, hI, fun t => ?_⟩
  have hgc : Continuous fun x => realValAt x e :=
    continuousOn_univ.1 (integrand_continuousOn e isOpen_univ fun s _ => hcond s)
  have hd : HasDerivAt (fun u => H 0 + ∫ x in (0 : ℝ)..u, realValAt x e) (realValAt t e) t :=
    (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.aestronglyMeasurable.stronglyMeasurableAtFilter) hgc.continuousAt).const_add _
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  simp only [hI 0 u]; ring

end Risch.Analytic.A6r
