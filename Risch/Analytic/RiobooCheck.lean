import Risch.Analytic.Rioboo

/-!
# ADR 0069 stage R2 (Rioboo step 2): the checked certificate (trust base; for sign-off before merging)

Part 1: the chain checker over `ℚ[x]` (CompPoly) and its soundness: an accepted chain is a `RiobooChain` (D-RC) of the
images in `ℝ[X]`. No gcd is computed: every check is a product compared with a witness (CLAUDE.md, kernel checks).
-/

open Polynomial

namespace Risch.Analytic.A6r

open Risch Risch.Build Risch.Analytic.A6 Risch.Analytic.A6b Risch.Analytic.A6c

/-- `ℚ[x]` (CompPoly) into `ℝ[X]`. -/
noncomputable def toR : Poly ℚ →+* ℝ[X] :=
  (Polynomial.mapRingHom (algebraMap ℚ ℝ)).comp (CompPoly.CPolynomial.ringEquiv (R := ℚ)).toRingHom

/-- **D-CW (certificate language).** A chain witness: `LogToAtan`'s steps with their data. -/
inductive ChainW where
  | div (P : Poly ℚ)
  | swap (w : ChainW)
  | step (C D G P qa qb : Poly ℚ) (w : ChainW)
  deriving DecidableEq

/-- **D-CC (checker).** The chain's arctangent arguments if `w` is a chain for `(A, B)`: every condition is a
comparison of products. -/
def checkChain : Poly ℚ → Poly ℚ → ChainW → Option (List (Poly ℚ))
  | A, B, .div P => if B ≠ 0 ∧ A = P * B then some [P] else none
  | A, B, .swap w => checkChain (-B) A w
  | A, B, .step C D G P qa qb w =>
    if G ≠ 0 ∧ A = G * qa ∧ B = G * qb ∧ B * D - A * C = G ∧ A * D + B * C = P * G then
      (checkChain D C w).map (P :: ·)
    else none

/-- **R2-C (soundness of the chain checker).** -/
theorem checkChain_sound {A B : Poly ℚ} {w : ChainW} {Ps : List (Poly ℚ)}
    (h : checkChain A B w = some Ps) : RiobooChain (toR A) (toR B) (Ps.map toR) := by
  induction w generalizing A B Ps with
  | div P =>
    simp only [checkChain] at h
    split_ifs at h with hc
    cases h
    refine RiobooChain.div ?_ (by rw [hc.2, map_mul])
    intro h0
    apply hc.1
    exact (map_eq_zero_iff toR (by
      intro p q hpq
      exact (CompPoly.CPolynomial.ringEquiv (R := ℚ)).injective
        (Polynomial.map_injective _ (algebraMap ℚ ℝ).injective hpq))).1 h0
  | swap w ih =>
    simp only [checkChain] at h
    exact RiobooChain.swap (by simpa [map_neg] using ih h)
  | step C D G P qa qb w ih =>
    simp only [checkChain] at h
    split_ifs at h with hc
    obtain ⟨Ps', hPs', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨hG, hA, hB, hbez, hP⟩ := hc
    have hinj : Function.Injective toR := fun p q hpq =>
      (CompPoly.CPolynomial.ringEquiv (R := ℚ)).injective
        (Polynomial.map_injective _ (algebraMap ℚ ℝ).injective hpq)
    refine RiobooChain.step (C := toR C) (D := toR D) (G := toR G) ((map_ne_zero_iff toR hinj).2 hG)
      ⟨toR qa, by rw [hA, map_mul]⟩ ⟨toR qb, by rw [hB, map_mul]⟩
      (by rw [← map_mul, ← map_mul, ← map_sub, hbez]) (by rw [← map_mul, ← map_mul, ← map_add, hP, map_mul])
      (ih hPs')

/-! ## Part 2: the roots, in `ℚ(i)` -/

/-- Gaussian rationals as pairs `(a, b) ↦ a + bi`: product. -/
def gmul (u v : ℚ × ℚ) : ℚ × ℚ := (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Powers. -/
def gpow (u : ℚ × ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | k + 1 => gmul (gpow u k) u

/-- `R(a + bi)`, exactly. -/
def gEval (R : Poly ℚ) (u : ℚ × ℚ) : ℚ × ℚ :=
  ((List.range (R.natDegree + 1)).map fun k => (R.coeff k * (gpow u k).1, R.coeff k * (gpow u k).2)).foldr
    (fun a b => (a.1 + b.1, a.2 + b.2)) (0, 0)

/-- The complex number of a pair. -/
noncomputable def toC (u : ℚ × ℚ) : ℂ := (u.1 : ℂ) + (u.2 : ℂ) * Complex.I

theorem toC_gmul (u v : ℚ × ℚ) : toC (gmul u v) = toC u * toC v := by
  simp only [toC, gmul]; push_cast; ring_nf; rw [Complex.I_sq]; ring

theorem toC_gpow (u : ℚ × ℚ) (k : ℕ) : toC (gpow u k) = toC u ^ k := by
  induction k with
  | zero => simp [gpow, toC]
  | succ k ih => rw [gpow, toC_gmul, ih, pow_succ]

theorem toC_injective : Function.Injective toC := by
  intro u v h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [toC] at h1 h2
  exact Prod.ext h1 h2

theorem toC_foldr (l : List (ℚ × ℚ)) :
    toC (l.foldr (fun a b => (a.1 + b.1, a.2 + b.2)) (0, 0)) = (l.map toC).sum := by
  induction l with
  | nil => simp [toC]
  | cons a l ih => rw [List.foldr_cons, List.map_cons, List.sum_cons, ← ih]; simp only [toC]; push_cast; ring

theorem list_range_sum (f : ℕ → ℂ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem toC_gEval (R : Poly ℚ) (u : ℚ × ℚ) :
    toC (gEval R u) = ((CompPoly.CPolynomial.toPoly R).map (algebraMap ℚ ℂ)).eval (toC u) := by
  rw [gEval, toC_foldr, Polynomial.eval_eq_sum_range' (n := R.natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le (by rw [CompPoly.CPolynomial.natDegree_toPoly]; omega)),
    List.map_map, list_range_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, Polynomial.coeff_map]
  rw [← toC_gpow, CompPoly.CPolynomial.coeff_toPoly]
  simp only [toC, eq_ratCast]
  push_cast; ring

/-- **D-RT (checker).** The listed pairs are distinct roots of `R` in `ℚ(i)`, as many as `deg R`. -/
def checkRoots (R : Poly ℚ) (rts : List (ℚ × ℚ)) : Bool :=
  decide rts.Nodup && rts.length == R.natDegree && rts.all fun u => gEval R u == (0, 0)

/-- **R2-R (soundness of the root checker).** The listed pairs are exactly `R`'s complex roots. -/
theorem checkRoots_sound {n : ℕ} (rs : RootSumX n) {rts : List (ℚ × ℚ)} (h : checkRoots rs.R rts = true) :
    rootsC rs = (rts.map toC).toFinset := by
  classical
  simp only [checkRoots, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨hnd, hlen⟩, hroot⟩ := h
  set P := (CompPoly.CPolynomial.toPoly rs.R).map (algebraMap ℚ ℂ) with hP
  have hdeg : P.natDegree ≤ rs.R.natDegree := by
    rw [hP]; exact (Polynomial.natDegree_map_le).trans (by rw [CompPoly.CPolynomial.natDegree_toPoly])
  have hcard : (rootsC rs).card ≤ rs.R.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hdeg)
  have hnd' : (rts.map toC).Nodup := (List.nodup_map_iff toC_injective).2 hnd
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
  have hsub : (rts.map toC).toFinset ⊆ rootsC rs := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    simp only [rootsC, Multiset.mem_toFinset]
    refine (Polynomial.mem_roots' ).2 ⟨hP0', ?_⟩
    rw [Polynomial.IsRoot, ← hP, ← toC_gEval, hroot u hu]
    simp [toC]
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [List.toFinset_card_of_nodup hnd', List.length_map, hlen]
  exact hcard

/-! ## Part 3: polynomial witnesses, their germs, their real values, and the no-root check -/

/-- A polynomial in `x` with rational coefficients, read in level `n`. -/
def polyLvl (n : ℕ) (q : Poly ℚ) : Lvl n :=
  ((List.range (q.natDegree + 1)).map fun k => ((q.coeff k : ℚ) : Lvl n) * Lvl.x n ^ k).sum

/-- Its complex function. -/
noncomputable def evalC (q : Poly ℚ) (z : ℂ) : ℂ := ((CompPoly.CPolynomial.toPoly q).map (algebraMap ℚ ℂ)).eval z

theorem list_range_sum' {R : Type*} [AddCommMonoid R] (f : ℕ → R) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem polyLvl_eq (n : ℕ) (q : Poly ℚ) :
    polyLvl n q = (CompPoly.CPolynomial.toPoly q).eval₂ (algebraMap ℚ (Lvl n)) (Lvl.x n) := by
  rw [polyLvl, list_range_sum', Polynomial.eval₂_eq_sum_range' _
    (lt_of_le_of_lt (le_of_eq (CompPoly.CPolynomial.natDegree_toPoly q).symm) (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [CompPoly.CPolynomial.coeff_toPoly, eq_ratCast]

/-- A complex polynomial's function, as a germ: evaluation at `X`. -/
theorem mk_polyEval {z₀ : ℂ} (p : ℂ[X]) (hp : AnalyticAt ℂ (fun z => p.eval z) z₀) :
    mk z₀ (fun z => p.eval z) hp.meromorphicAt = p.eval₂ (algebraMap ℂ (M z₀)) (X z₀) := by
  induction p using Polynomial.induction_on' with
  | add p q hp' hq' =>
    have hpa : AnalyticAt ℂ (fun z => p.eval z) z₀ := (Polynomial.differentiable p).analyticAt z₀
    have hqa : AnalyticAt ℂ (fun z => q.eval z) z₀ := (Polynomial.differentiable q).analyticAt z₀
    rw [Polynomial.eval₂_add, ← hp' hpa, ← hq' hqa, mk_add, mk_eq_mk]
    exact Filter.Eventually.of_forall fun z => by simp
  | monomial k a =>
    rw [Polynomial.eval₂_monomial]
    show _ = mk z₀ (fun _ => a) (MeromorphicAt.const a z₀) * (mk z₀ id (MeromorphicAt.id z₀)) ^ k
    rw [mk_pow, mk_mul, mk_eq_mk]
    exact Filter.Eventually.of_forall fun z => by simp [Polynomial.eval_monomial]

/-- **The germ of a witness.** A map reading `x` as `X` sends `polyLvl n q` to the germ of `evalC q`. -/
theorem polyLvl_germ {n : ℕ} {z₀ : ℂ} (φ : Lvl n →+* M z₀) (hx : φ (Lvl.x n) = X z₀) (q : Poly ℚ) :
    ∃ h : AnalyticAt ℂ (evalC q) z₀, φ (polyLvl n q) = mk z₀ (evalC q) h.meromorphicAt := by
  have hA : AnalyticAt ℂ (evalC q) z₀ := (Polynomial.differentiable _).analyticAt z₀
  refine ⟨hA, ?_⟩
  rw [polyLvl_eq, Polynomial.hom_eval₂, hx]
  have : φ.comp (algebraMap ℚ (Lvl n)) = (algebraMap ℂ (M z₀)).comp (algebraMap ℚ ℂ) := RingHom.ext_rat _ _
  rw [this, ← Polynomial.eval₂_map, ← mk_polyEval _ hA]
  rfl

/-- The real reading of a witness. -/
noncomputable def evalR (q : Poly ℚ) (t : ℝ) : ℝ := (toR q).eval t

theorem evalC_ofReal (q : Poly ℚ) (t : ℝ) : evalC q t = (evalR q t : ℂ) := by
  simp only [evalC, evalR, toR, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    Polynomial.coe_mapRingHom, CompPoly.CPolynomial.ringEquiv_apply]
  have : algebraMap ℚ ℂ = (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) := RingHom.ext_rat _ _
  rw [this, ← Polynomial.map_map, Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (algebraMap ℝ ℂ) t

/-- A witness as an expression: `Σ cₖ·xᵏ`. -/
def polyE (q : Poly ℚ) : Risch.Build.Expr :=
  ((List.range (q.natDegree + 1)).map fun k =>
    (Risch.Build.Expr.mul (.rat (q.coeff k)) (.zpow .x k))).foldr .add (.rat 0)

theorem realValAt_foldr_add (t : ℝ) (l : List Risch.Build.Expr) :
    Risch.Interval.realValAt t (l.foldr .add (.rat 0)) = (l.map (Risch.Interval.realValAt t)).sum := by
  induction l with
  | nil => simp [Risch.Interval.realValAt]
  | cons a l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, Risch.Interval.realValAt, ih]

theorem realValAt_polyE (q : Poly ℚ) (t : ℝ) : Risch.Interval.realValAt t (polyE q) = evalR q t := by
  rw [polyE, realValAt_foldr_add, List.map_map, list_range_sum', evalR, toR, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, CompPoly.CPolynomial.ringEquiv_apply, Polynomial.coe_mapRingHom,
    Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _
      (lt_of_le_of_lt (le_of_eq (CompPoly.CPolynomial.natDegree_toPoly q).symm) (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, Risch.Interval.realValAt, CompPoly.CPolynomial.coeff_toPoly, eq_ratCast,
    zpow_natCast]

/-- **D-NR (checker).** No root of `q` on `[l, u]`: the interval evaluator's enclosure excludes `0`. -/
def noRootOn (prec : ℕ) (q : Poly ℚ) (l u : ℚ) : Bool :=
  let I := Risch.Interval.evalIAt prec (Inclusion.Interval.Icc (Risch.Interval.dDown l prec)
    (Risch.Interval.dUp u prec)) (polyE q)
  Risch.Interval.posB I || Risch.Interval.negB I

theorem mem_Icc_du {prec : ℕ} {l u : ℚ} {t : ℝ} (hl : (l : ℝ) ≤ t) (hu : t ≤ u) :
    Risch.Interval.Mem t (Inclusion.Interval.Icc (Risch.Interval.dDown l prec) (Risch.Interval.dUp u prec)) := by
  refine Risch.Interval.mem_Icc (fun c hc => ?_) (fun c hc => ?_) <;> cases hc
  · exact Risch.Interval.dDown_le_real prec hl
  · exact Risch.Interval.le_dUp_real prec hu

theorem noRootOn_sound {prec : ℕ} {q : Poly ℚ} {l u : ℚ} (h : noRootOn prec q l u = true) {t : ℝ}
    (hl : (l : ℝ) ≤ t) (hu : t ≤ u) : evalR q t ≠ 0 := by
  have hm := Risch.Interval.evalIAt_mem prec (mem_Icc_du (prec := prec) hl hu) (polyE q)
  rw [realValAt_polyE] at hm
  simp only [noRootOn, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (Risch.Interval.posB_spec hm h).ne'
  · exact (Risch.Interval.negB_spec hm h).ne

/-! ## Part 4: the certificate, its checker, and the definite integral it gives -/

/-- `Σₖ Re((a + bi)ᵏ)·qₖ` and `Σₖ Im((a + bi)ᵏ)·qₖ`: `S(a + bi, x) = A + iB` for `S = Σ qₖ·Zᵏ`. -/
def partA (qs : List (Poly ℚ)) (r : ℚ × ℚ) : Poly ℚ :=
  ((List.range qs.length).map fun k => CompPoly.CPolynomial.C (gpow r k).1 * qs.getD k 0).sum

def partB (qs : List (Poly ℚ)) (r : ℚ × ℚ) : Poly ℚ :=
  ((List.range qs.length).map fun k => CompPoly.CPolynomial.C (gpow r k).2 * qs.getD k 0).sum

/-- **D-RW (certificate language).** A root sum's witnesses: `S`'s coefficients as polynomials in `x` (the `k`-th
coefficient is `qs[k]`), `R`'s roots in `ℚ(i)`, and one chain per root (read for the non-real ones). -/
structure RootW where
  qs : List (Poly ℚ)
  roots : List (ℚ × ℚ)
  chains : List ChainW

/-- **D-RC2 (certificate language).** A Rioboo certificate for an `integral` answer of `integrateExpr` and an
interval: `v` and each log argument as quotients of polynomials in `x`; each root sum's witnesses; an open interval
`(l, u)` with a subdivision `pts` of `[l, u]` and a precision for the interval evaluator. -/
structure RiobooCert where
  v : Poly ℚ × Poly ℚ
  logs : List (Poly ℚ × Poly ℚ)
  rootW : List RootW
  l : ℚ
  u : ℚ
  pts : List ℚ
  prec : ℕ

/-- Consecutive pairs of a list. -/
def pairs : List ℚ → List (ℚ × ℚ)
  | x :: y :: rest => (x, y) :: pairs (y :: rest)
  | _ => []

/-- `pts` runs strictly upwards from `l` to `u`. -/
def checkSubdiv (pts : List ℚ) (l u : ℚ) : Bool :=
  pts.head? == some l && pts.getLast? == some u && (pairs pts).all fun p => decide (p.1 < p.2)

/-- The polynomials that must not vanish on `[l, u]`: `v`'s denominator, each log argument's numerator and
denominator, and for each root `A² + B²` (non-real) or `A` (real). -/
def nonzeroPolys (cert : RiobooCert) : List (Poly ℚ) :=
  [cert.v.2] ++ cert.logs.flatMap (fun w => [w.1, w.2]) ++
    cert.rootW.flatMap fun w => w.roots.map fun r =>
      if r.2 = 0 then partA w.qs r else partA w.qs r * partA w.qs r + partB w.qs r * partB w.qs r

/-- A root sum's witnesses checked against the run's root sum. -/
def checkRootW {n : ℕ} (rs : RootSumX n) (w : RootW) : Bool :=
  w.qs.length == rs.S.natDegree + 1 &&
    (List.range w.qs.length).all (fun k => decide (rs.S.coeff k = polyLvl n (w.qs.getD k 0))) &&
    checkRoots rs.R w.roots && w.chains.length == w.roots.length &&
    (w.roots.zip w.chains).all fun rc => rc.1.2 == 0 || (checkChain (partA w.qs rc.1) (partB w.qs rc.1) rc.2).isSome

/-- **D-RK (checker, trust base).** The Rioboo certificate for `c` (an answer of `integrateExpr e`) and endpoints
`a`, `b`: the witnesses match the run's own elements, the roots and chains check, the subdivision covers `[l, u]`
with `l < a, b < u`, and on every piece the conditions of `e` hold and no listed polynomial vanishes. -/
def checkRioboo (e : Risch.Build.Expr) {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f)
    (cert : RiobooCert) (a b : ℚ) : Bool :=
  decide (c.v = polyLvl n cert.v.1 / polyLvl n cert.v.2) &&
  c.logs.length == cert.logs.length &&
  (c.logs.zip cert.logs).all (fun p => decide (p.1.2 = polyLvl n p.2.1 / polyLvl n p.2.2)) &&
  c.roots.length == cert.rootW.length &&
  (c.roots.zip cert.rootW).all (fun p => checkRootW p.1 p.2) &&
  decide (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) &&
  checkSubdiv cert.pts cert.l cert.u &&
  (pairs cert.pts).all (fun p =>
    (nonzeroPolys cert).all (fun q => noRootOn cert.prec q p.1 p.2) &&
    e.conditions.all (fun cd => Risch.Interval.checkRealAt cert.prec
      (Inclusion.Interval.Icc (Risch.Interval.dDown p.1 cert.prec) (Risch.Interval.dUp p.2 cert.prec)) cd))


/-! ### Lemmas for R2-I -/

theorem mem_le_last : ∀ (pts : List ℚ) (y : ℚ), pts.getLast? = some y → (∀ p ∈ pairs pts, p.1 < p.2) →
    ∀ x ∈ pts, x ≤ y
  | [], _, h, _, _, _ => by simp at h
  | [z], y, hy, _, x, hx => by simp at hy hx; rw [hx, hy]
  | z :: w :: rest, y, hy, hs, x, hx => by
    have ih := mem_le_last (w :: rest) y (by simpa using hy) (fun p hp => hs p (by simp [pairs, hp]))
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ((hs (x, w) (by simp [pairs])).trans_le (ih w (by simp))).le
    · exact ih x hx

theorem pairs_cover : ∀ (pts : List ℚ) (x y : ℚ), pts.head? = some x → pts.getLast? = some y →
    (∀ p ∈ pairs pts, p.1 < p.2) → ∀ t : ℝ, (x : ℝ) ≤ t → t ≤ y → x < y →
    ∃ p ∈ pairs pts, (p.1 : ℝ) ≤ t ∧ t ≤ p.2
  | [], _, _, h, _, _, _, _, _, _ => by simp at h
  | [z], x, y, hx, hy, _, t, h1, h2, hxy => by
    simp at hx hy; subst hx; subst hy; exact absurd hxy (lt_irrefl _)
  | z :: w :: rest, x, y, hx, hy, hs, t, h1, h2, hxy => by
    simp only [List.head?_cons, Option.some.injEq] at hx
    subst hx
    by_cases htw : t ≤ (w : ℝ)
    · exact ⟨(z, w), by simp [pairs], h1, htw⟩
    · push Not at htw
      have hs' : ∀ p ∈ pairs (w :: rest), p.1 < p.2 := fun p hp => hs p (by simp [pairs, hp])
      have hwy : w < y ∨ w = y :=
        lt_or_eq_of_le (mem_le_last (z :: w :: rest) y hy hs w (by simp))
      rcases hwy with hwy | hwy
      · obtain ⟨p, hp, hp1, hp2⟩ := pairs_cover (w :: rest) w y rfl (by simpa using hy) hs' t htw.le h2 hwy
        exact ⟨p, by simp [pairs, hp], hp1, hp2⟩
      · subst hwy; exact absurd h2 (not_le.2 htw)

/-- The facts an accepted certificate gives, unpacked. -/
theorem checkRioboo_spec {e : Expr} {n : ℕ} {T : Tower n} {f : Lvl n} {c : TowerIntegralCert T f}
    {cert : RiobooCert} {a b : ℚ} (hk : checkRioboo e c cert a b = true) :
    c.v = polyLvl n cert.v.1 / polyLvl n cert.v.2 ∧
    c.logs.length = cert.logs.length ∧
    (∀ p ∈ c.logs.zip cert.logs, p.1.2 = polyLvl n p.2.1 / polyLvl n p.2.2) ∧
    c.roots.length = cert.rootW.length ∧
    (∀ p ∈ c.roots.zip cert.rootW, checkRootW p.1 p.2 = true) ∧
    (cert.l < a ∧ a < cert.u ∧ cert.l < b ∧ b < cert.u) ∧
    (∀ t : ℝ, (cert.l : ℝ) ≤ t → t ≤ cert.u → (∀ q ∈ nonzeroPolys cert, evalR q t ≠ 0) ∧
      ∀ cd ∈ e.conditions, cd.RealHoldsAt t) := by
  simp only [checkRioboo, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hv, hll⟩, hlog⟩, hrl⟩, hroot⟩, hab⟩, hsub⟩, hall⟩ := hk
  refine ⟨hv, hll, hlog, hrl, hroot, hab, fun t ht1 ht2 => ?_⟩
  simp only [checkSubdiv, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hsub
  obtain ⟨⟨hh, hl⟩, hs⟩ := hsub
  have hlu : cert.l < cert.u := hab.1.trans hab.2.1
  obtain ⟨p, hp, hp1, hp2⟩ := pairs_cover cert.pts cert.l cert.u hh hl hs t ht1 ht2 hlu
  obtain ⟨hnz, hcd⟩ := hall p hp
  exact ⟨fun q hq => noRootOn_sound (hnz q hq) hp1 hp2,
    fun cd hcd' => Risch.Interval.checkRealAt_sound (mem_Icc_du hp1 hp2) (hcd cd hcd')⟩

theorem evalR_C_mul (c : ℚ) (q : Poly ℚ) (t : ℝ) :
    evalR (CompPoly.CPolynomial.C c * q) t = (c : ℝ) * evalR q t := by
  simp only [evalR, map_mul, Polynomial.eval_mul]
  congr 1
  simp [toR, CompPoly.CPolynomial.ringEquiv_apply, CompPoly.CPolynomial.C_toPoly]

theorem evalR_sum (l : List (Poly ℚ)) (t : ℝ) : evalR l.sum t = (l.map fun q => evalR q t).sum := by
  induction l with
  | nil => simp [evalR]
  | cons q l ih => rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]; simp [evalR]

/-- **The Gaussian expansion.** `Σₖ qₖ(t)·(a + bi)ᵏ = A(t) + i·B(t)`. -/
theorem sum_gauss (qs : List (Poly ℚ)) (r : ℚ × ℚ) (t : ℝ) :
    ((List.range qs.length).map fun k => (evalR (qs.getD k 0) t : ℂ) * toC r ^ k).sum =
      (evalR (partA qs r) t : ℂ) + (evalR (partB qs r) t : ℂ) * Complex.I := by
  rw [partA, partB, evalR_sum, evalR_sum, List.map_map, List.map_map, list_range_sum, list_range_sum'
    (R := ℝ), list_range_sum' (R := ℝ)]
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, evalR_C_mul]
  rw [← toC_gpow]
  simp only [toC]
  push_cast; ring

theorem gpow_real (a : ℚ) (k : ℕ) : (gpow (a, 0) k).2 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gpow, gmul, ih]

theorem partB_real (qs : List (Poly ℚ)) (a : ℚ) (t : ℝ) : evalR (partB qs (a, 0)) t = 0 := by
  rw [partB, evalR_sum, List.map_map]
  refine List.sum_eq_zero fun x hx => ?_
  simp only [List.mem_map, List.mem_range, Function.comp_apply] at hx
  obtain ⟨k, -, rfl⟩ := hx
  rw [evalR_C_mul, gpow_real]; simp

/-- A lookup in a zip of equal lengths finds an entry for every member. -/
theorem find_zip {α β : Type*} (l : List α) (l' : List β) (hl : l.length = l'.length) (P : α → Prop)
    [DecidablePred P] {x : α} (hx : x ∈ l) (hP : P x) :
    ∃ p, (l.zip l').find? (fun p => decide (P p.1)) = some p ∧ p ∈ l.zip l' ∧ P p.1 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < l'.length := hl ▸ hi
  cases hf : (l.zip l').find? (fun p => decide (P p.1)) with
  | none =>
    exfalso
    have := List.find?_eq_none.1 hf (l[i], l'[i]) (List.mem_iff_getElem.2 ⟨i, by simp [hi, hi'], by simp⟩)
    simp [hP] at this
  | some p =>
    exact ⟨p, rfl, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩


/-- The germ of a quotient of witnesses, with its real representative. -/
theorem quot_germ {n : ℕ} {t : ℝ} (φ : Lvl n →+* M (t : ℂ)) (hx : φ (Lvl.x n) = X (t : ℂ)) (q₁ q₂ : Poly ℚ)
    (h₂ : evalR q₂ t ≠ 0) :
    ∃ g : ℂ → ℂ, ∃ hg : AnalyticAt ℂ g t, φ (polyLvl n q₁ / polyLvl n q₂) = mk (t : ℂ) g hg.meromorphicAt ∧
      ∀ s : ℝ, (((evalR q₁ s / evalR q₂ s : ℝ)) : ℂ) = g s := by
  obtain ⟨h1, e1⟩ := polyLvl_germ φ hx q₁
  obtain ⟨h2, e2⟩ := polyLvl_germ φ hx q₂
  have h2t : evalC q₂ (t : ℂ) ≠ 0 := by rw [evalC_ofReal]; exact_mod_cast h₂
  refine ⟨fun z => evalC q₁ z / evalC q₂ z, h1.div h2 h2t, ?_, fun s => by simp [evalC_ofReal]⟩
  rw [map_div₀, e1, e2, div_eq_mul_inv, mk_inv _ h2 h2t, mk_mul, mk_eq_mk]
  exact Filter.Eventually.of_forall fun z => by simp [div_eq_mul_inv]

/-- Finite sums of germs. -/
theorem mk_finset_sum {z₀ : ℂ} (s : Finset ℕ) (f : ℕ → ℂ → ℂ) (hf : ∀ k, AnalyticAt ℂ (f k) z₀)
    (hS : AnalyticAt ℂ (fun z => ∑ k ∈ s, f k z) z₀) :
    ∑ k ∈ s, mk z₀ (f k) (hf k).meromorphicAt = mk z₀ (fun z => ∑ k ∈ s, f k z) hS.meromorphicAt := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show (0 : M z₀) = mk z₀ (fun _ => 0) (MeromorphicAt.const 0 z₀) from rfl, mk_eq_mk]
    exact Filter.Eventually.of_forall fun z => by simp
  | insert k s hk ih =>
    have hS' : AnalyticAt ℂ (fun z => ∑ j ∈ s, f j z) z₀ := Finset.analyticAt_fun_sum s fun j _ => hf j
    rw [Finset.sum_insert hk, ih hS', mk_add, mk_eq_mk]
    exact Filter.Eventually.of_forall fun z => by simp [Finset.sum_insert hk]

/-- `S(α)` read through `φ`, by `S`'s coefficients. -/
theorem rootArg_coeffs {n : ℕ} {z₀ : ℂ} (φ : Lvl n →+* M z₀) (rs : RootSumX n) (α : ℂ) :
    rootArg z₀ φ rs α = ∑ k ∈ Finset.range (rs.S.natDegree + 1),
      φ (rs.S.coeff k) * algebraMap ℂ (M z₀) α ^ k := by
  rw [rootArg, Polynomial.eval_eq_sum_range' (n := rs.S.natDegree + 1)
    (lt_of_le_of_lt Polynomial.natDegree_map_le
      (by rw [← CompPoly.CPolynomial.natDegree_toPoly]; exact Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.coeff_map, CompPoly.CPolynomial.coeff_toPoly]


theorem mem_nonzero_v (cert : RiobooCert) : cert.v.2 ∈ nonzeroPolys cert := by simp [nonzeroPolys]

theorem mem_nonzero_log {cert : RiobooCert} {w : Poly ℚ × Poly ℚ} (hw : w ∈ cert.logs) :
    w.1 ∈ nonzeroPolys cert ∧ w.2 ∈ nonzeroPolys cert := by
  constructor <;>
  · simp only [nonzeroPolys, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨w, hw, by simp⟩)

theorem mem_nonzero_root {cert : RiobooCert} {w : RootW} (hw : w ∈ cert.rootW) {r : ℚ × ℚ} (hr : r ∈ w.roots) :
    (if r.2 = 0 then partA w.qs r else partA w.qs r * partA w.qs r + partB w.qs r * partB w.qs r) ∈
      nonzeroPolys cert := by
  simp only [nonzeroPolys, List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inr ⟨w, hw, r, hr, rfl⟩

open Classical in
/-- The representative of `v`. -/
noncomputable def vFn (cert : RiobooCert) (t : ℝ) : ℂ := ((evalR cert.v.1 t / evalR cert.v.2 t : ℝ) : ℂ)

open Classical in
/-- The representative of a log argument (looked up in the certificate). -/
noncomputable def uFn {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCert)
    (g : Lvl n) (t : ℝ) : ℂ :=
  match (c.logs.zip cert.logs).find? (fun p => decide (p.1.2 = g)) with
  | some p => ((evalR p.2.1 t / evalR p.2.2 t : ℝ) : ℂ)
  | none => 0

open Classical in
/-- A root sum's witnesses (looked up in the certificate). -/
noncomputable def rootWOf {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCert)
    (rs : RootSumX n) : Option RootW :=
  ((c.roots.zip cert.rootW).find? (fun p => decide (p.1 = rs))).map (·.2)

/-- The representative of a root-sum term `S(α)`: `Σₖ qₖ(t)·αᵏ`. -/
noncomputable def sFn {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCert)
    (rs : RootSumX n) (α : ℂ) (t : ℝ) : ℂ :=
  match rootWOf c cert rs with
  | some w => ((List.range w.qs.length).map fun k => (evalR (w.qs.getD k 0) t : ℂ) * α ^ k).sum
  | none => 0

open Classical in
/-- The chain's arctangent arguments for `α` (looked up), as real polynomials. -/
noncomputable def psOf {n : ℕ} {T : Tower n} {f : Lvl n} (c : TowerIntegralCert T f) (cert : RiobooCert)
    (rs : RootSumX n) (α : ℂ) : List ℝ[X] :=
  match rootWOf c cert rs with
  | some w =>
    match (w.roots.zip w.chains).find? (fun rc => decide (toC rc.1 = α)) with
    | some rc => ((checkChain (partA w.qs rc.1) (partB w.qs rc.1) rc.2).getD []).map toR
    | none => []
  | none => []

/-- **R2-I (the definite integral, checked).** If `integrateExpr e` answers `integral` with certificate `c` and the
Rioboo certificate is accepted for `a`, `b`, then `∫_a^b realValAt · e` is the real form with Rioboo's arguments
`θ_α = −Σ arctan P`, read off the certificate: a closed form. -/
theorem integrateExpr_definite (e : Risch.Build.Expr) (rc : RepCert) (o : RepOut) (h : repOf e rc = .ok o)
    (c : TowerIntegralCert o.T o.top) (hc : checkTowerIntegral o.T o.top c = true)
    (hr : integrateExpr e = .ran rc o h (.integral c hc)) (cert : RiobooCert) (a b : ℚ)
    (hk : checkRioboo e c cert a b = true) :
    ∫ x in (a : ℝ)..b, Risch.Interval.realValAt x e =
      realForm c (vFn cert) (uFn c cert) (sFn c cert) (fun rs α x => -atanSum (psOf c cert rs α) x) b -
        realForm c (vFn cert) (uFn c cert) (sFn c cert) (fun rs α x => -atanSum (psOf c cert rs α) x) a := by
  classical
  obtain ⟨hv, hll, hlog, hrl, hroot, ⟨hla, hau, hlb, hbu⟩, hJ⟩ := checkRioboo_spec hk
  set J : Set ℝ := Set.Ioo (cert.l : ℝ) cert.u with hJdef
  have hcond : ∀ s ∈ J, ∀ cd ∈ e.conditions, cd.RealHoldsAt s := fun s hs => (hJ s hs.1.le hs.2.le).2
  have hnz : ∀ s ∈ J, ∀ q ∈ nonzeroPolys cert, evalR q s ≠ 0 := fun s hs => (hJ s hs.1.le hs.2.le).1
  choose φ hφ using fun s (hs : s ∈ J) => (integral_germ_real e rc o h c hc hr s (hcond s hs)).2.1
  have hx : ∀ s (hs : s ∈ J), φ s hs (Lvl.x o.n) = X (s : ℂ) := fun s hs => (hφ s hs).1.2.1
  -- the root sums' witnesses
  have hW : ∀ rs ∈ c.roots, ∃ w, rootWOf c cert rs = some w ∧ w ∈ cert.rootW ∧ checkRootW rs w = true := by
    intro rs hrs
    obtain ⟨p, hfind, hp, hp1⟩ := find_zip c.roots cert.rootW hrl (fun r => r = rs) hrs rfl
    refine ⟨p.2, by simp [rootWOf, hfind], (List.of_mem_zip hp).2, ?_⟩
    have := hroot p hp
    rwa [hp1] at this
  -- unpacking a root sum's check
  have hRW : ∀ {rs : RootSumX o.n} {w : RootW}, checkRootW rs w = true →
      w.qs.length = rs.S.natDegree + 1 ∧ (∀ k < w.qs.length, rs.S.coeff k = polyLvl o.n (w.qs.getD k 0)) ∧
      checkRoots rs.R w.roots = true ∧ w.chains.length = w.roots.length ∧
      ∀ rc ∈ w.roots.zip w.chains, rc.1.2 = 0 ∨ (checkChain (partA w.qs rc.1) (partB w.qs rc.1) rc.2).isSome := by
    intro rs w hw
    simp only [checkRootW, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
      List.mem_range, Bool.or_eq_true] at hw
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw
    exact ⟨h1, h2, h3, h4, h5⟩
  -- the chain lookups: `A`, `B` read the same entry as `psOf`
  let Af : RootSumX o.n → ℂ → ℝ[X] := fun rs α =>
    match rootWOf c cert rs with
    | some w => match (w.roots.zip w.chains).find? (fun rc => decide (toC rc.1 = α)) with
      | some rc => toR (partA w.qs rc.1)
      | none => 0
    | none => 0
  let Bf : RootSumX o.n → ℂ → ℝ[X] := fun rs α =>
    match rootWOf c cert rs with
    | some w => match (w.roots.zip w.chains).find? (fun rc => decide (toC rc.1 = α)) with
      | some rc => toR (partB w.qs rc.1)
      | none => 0
    | none => 0
  -- `S(α) = A + iB` on `J`, and nonzero there
  have hSab : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∃ w r, rootWOf c cert rs = some w ∧ w ∈ cert.rootW ∧
      r ∈ w.roots ∧ toC r = α ∧ ∀ s : ℝ, sFn c cert rs α s =
        (evalR (partA w.qs r) s : ℂ) + (evalR (partB w.qs r) s : ℂ) * Complex.I := by
    intro rs hrs α hα
    obtain ⟨w, hw, hwm, hck⟩ := hW rs hrs
    obtain ⟨-, -, hroots, -, -⟩ := hRW hck
    rw [checkRoots_sound rs hroots] at hα
    simp only [List.mem_toFinset, List.mem_map] at hα
    obtain ⟨r, hr, rfl⟩ := hα
    exact ⟨w, r, hw, hwm, hr, rfl, fun s => by simp only [sFn, hw]; exact sum_gauss w.qs r s⟩
  -- `v`
  have hV : RealRep (J \ ∅) (fun s hs => φ s hs.1 c.v) (vFn cert) := by
    intro t ht
    obtain ⟨g, hg, eg, hgs⟩ := quot_germ (φ t ht.1) (hx t ht.1) cert.v.1 cert.v.2
      (hnz t ht.1 _ (mem_nonzero_v cert))
    exact ⟨g, hg, by rw [hv]; exact eg, Filter.Eventually.of_forall fun s => hgs s⟩
  -- the log arguments
  have hlogW : ∀ cu ∈ c.logs, ∃ w, (c.logs.zip cert.logs).find? (fun p => decide (p.1.2 = cu.2)) = some w ∧
      w.2 ∈ cert.logs ∧ cu.2 = polyLvl o.n w.2.1 / polyLvl o.n w.2.2 := by
    intro cu hcu
    obtain ⟨p, hfind, hp, hp1⟩ := find_zip c.logs cert.logs hll (fun cu' => cu'.2 = cu.2) hcu rfl
    exact ⟨p, hfind, (List.of_mem_zip hp).2, by rw [← hp1]; exact hlog p hp⟩
  have hU : ∀ cu ∈ c.logs, RealRep (J \ ∅) (fun s hs => φ s hs.1 cu.2) (uFn c cert cu.2) := by
    intro cu hcu t ht
    obtain ⟨w, hfind, hwm, hw⟩ := hlogW cu hcu
    obtain ⟨g, hg, eg, hgs⟩ := quot_germ (φ t ht.1) (hx t ht.1) w.2.1 w.2.2
      (hnz t ht.1 _ (mem_nonzero_log hwm).2)
    refine ⟨g, hg, by rw [hw]; exact eg, Filter.Eventually.of_forall fun s => ?_⟩
    simp only [uFn, hfind]
    exact hgs s
  have hU0 : ∀ cu ∈ c.logs, ∀ s ∈ J \ ∅, uFn c cert cu.2 s ≠ 0 := by
    intro cu hcu s hs
    obtain ⟨w, hfind, hwm, -⟩ := hlogW cu hcu
    simp only [uFn, hfind]
    have h1 := hnz s hs.1 w.2.1 (mem_nonzero_log hwm).1
    have h2 := hnz s hs.1 w.2.2 (mem_nonzero_log hwm).2
    exact_mod_cast div_ne_zero h1 h2
  -- the root-sum terms
  have hS : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs,
      RealRep (J \ ∅) (fun s hs => rootArg (s : ℂ) (φ s hs.1) rs α) (sFn c cert rs α) := by
    intro rs hrs α _ t ht
    have htJ : t ∈ J := Set.sdiff_subset ht
    obtain ⟨w, hw, -, hck⟩ := hW rs hrs
    obtain ⟨hlen, hcoef, -, -, -⟩ := hRW hck
    have hA : ∀ k, AnalyticAt ℂ (fun z => evalC (w.qs.getD k 0) z * α ^ k) (t : ℂ) := fun k =>
      ((Polynomial.differentiable _).analyticAt _).mul analyticAt_const
    have hSA : AnalyticAt ℂ (fun z => ∑ k ∈ Finset.range w.qs.length, evalC (w.qs.getD k 0) z * α ^ k) (t : ℂ) :=
      Finset.analyticAt_fun_sum _ fun k _ => hA k
    refine ⟨_, hSA, ?_, Filter.Eventually.of_forall fun s => ?_⟩
    · show rootArg (t : ℂ) (φ t htJ) rs α = _
      rw [rootArg_coeffs, ← hlen, ← mk_finset_sum _ _ hA hSA]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hcoef k (Finset.mem_range.1 hk)]
      obtain ⟨hga, hge⟩ := polyLvl_germ (φ t htJ) (hx t htJ) (w.qs.getD k 0)
      rw [hge, ← map_pow]
      show _ = mk (t : ℂ) _ ((hA k).meromorphicAt)
      rw [show algebraMap ℂ (M (t : ℂ)) (α ^ k) = mk (t : ℂ) (fun _ => α ^ k) (MeromorphicAt.const _ _) from rfl,
        mk_mul]
      rfl
    · simp only [sFn, hw, list_range_sum, evalC_ofReal]
  have hS0 : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, ∀ s ∈ J \ ∅, sFn c cert rs α s ≠ 0 := by
    intro rs hrs α hα s hs h0
    obtain ⟨w, r, -, hwm, hr, -, hSe⟩ := hSab rs hrs α hα
    rw [hSe] at h0
    have h1 := congrArg Complex.re h0
    have h2 := congrArg Complex.im h0
    simp at h1 h2
    have := hnz s hs.1 _ (mem_nonzero_root hwm hr)
    split_ifs at this with hr0
    · exact this h1
    · apply this
      simp only [evalR, map_add, map_mul, Polynomial.eval_add, Polynomial.eval_mul] at this ⊢
      simp only [evalR] at h1 h2
      rw [h1, h2]; ring
  -- the chains
  have hch : ∀ rs ∈ c.roots, ∀ α ∈ rootsC rs, α.im ≠ 0 →
      RiobooChain (Af rs α) (Bf rs α) (psOf c cert rs α) ∧
        ∀ s ∈ J \ ∅, sFn c cert rs α s = (((Af rs α).eval s : ℝ) : ℂ) + (((Bf rs α).eval s : ℝ) : ℂ) * Complex.I := by
    intro rs hrs α hα him
    obtain ⟨w, r, hw, -, hr, hrα, hSe⟩ := hSab rs hrs α hα
    obtain ⟨-, -, hroots, hcl, hchains⟩ := hRW (hW rs hrs |>.choose_spec.2.2 |> fun h => by
      obtain ⟨w', hw', -, hck⟩ := hW rs hrs; rw [hw] at hw'; cases hw'; exact hck)
    obtain ⟨rc, hfind, hrc, hrc1⟩ := find_zip w.roots w.chains hcl.symm (fun r' => toC r' = α) hr hrα
    have hrc1' : rc.1 = r := toC_injective (hrc1.trans hrα.symm)
    rcases hchains rc hrc with h0 | hsome
    · exfalso; apply him; rw [← hrα, ← hrc1', toC]; simp [h0]
    obtain ⟨Ps', hPs'⟩ := Option.isSome_iff_exists.1 hsome
    have hA : Af rs α = toR (partA w.qs rc.1) := by simp only [Af, hw, hfind]
    have hB : Bf rs α = toR (partB w.qs rc.1) := by simp only [Bf, hw, hfind]
    have hP : psOf c cert rs α = Ps'.map toR := by simp only [psOf, hw, hfind, hPs', Option.getD_some]
    refine ⟨by rw [hA, hB, hP]; exact checkChain_sound hPs', fun s _ => ?_⟩
    rw [hSe s, hA, hB, hrc1']
    rfl
  exact realForm_rioboo_integral e rc o h c hc hr J isOpen_Ioo isPreconnected_Ioo hcond φ
    (fun s hs => (hφ s hs).1) (fun s hs => (hφ s hs).2) ∅ (by simp) (vFn cert) (uFn c cert) (sFn c cert)
    hV hU hS hU0 hS0 Af Bf (psOf c cert) hch (a := a) (b := b)
    ⟨⟨by exact_mod_cast hla, by exact_mod_cast hau⟩, id⟩ ⟨⟨by exact_mod_cast hlb, by exact_mod_cast hbu⟩, id⟩
    (by simp)

end Risch.Analytic.A6r
