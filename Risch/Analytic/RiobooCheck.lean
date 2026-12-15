import Risch.Analytic.Rioboo

/-!
# ADR 0069 stage R2 (Rioboo step 2): the checked certificate (trust base; for sign-off before merging)

Part 1: the chain checker over `ℚ[x]` (CompPoly) and its soundness: an accepted chain is a `RiobooChain` (D-RC) of the
images in `ℝ[X]`. No gcd is computed: every check is a product compared with a witness (CLAUDE.md, kernel checks).
-/

open Polynomial

namespace Risch.Analytic.A6r

open Risch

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

end Risch.Analytic.A6r
