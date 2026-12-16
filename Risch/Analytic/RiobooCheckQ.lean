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

end Risch.Analytic.A6r
