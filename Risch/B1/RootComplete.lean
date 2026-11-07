import Risch.B1.Root

/-!
# B1 (ADR 0007, P4): root extraction is complete (R1)

The proofs of P4's stage statements (ADR 0007, "P4: the stage statements of R1's proof", signed
off 2026-11-07; Lean texts in Appendix G), following `nthRootC`'s three layers:

* R1a, R1b: `monicRoot` is sound, and complete in characteristic 0. The fold computes the
  coefficients top-down: once the top `i+1` coefficients are right, the coefficient of
  `X^(Nd−i−1)` in `r^N − rᵢ^N` is `N·r_{d−i−1}` (`pow_sub_pow_coeff`, through Mathlib's
  `Polynomial` and `toPoly`).
* R1c, R1d: reduced forms of `z^N` and `c·u`, by uniqueness of reduced representatives
  (`Frac.toRF_injective`).
* R1e: `rootFrac` is complete relative to its `base`.
* R1 (`nthRootC_complete`): induction on the level.
-/

namespace Risch.B1

open Risch Risch.Exp CompPoly CPolynomial

variable {K : Type} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- The coefficient of `X^(m + (N−1)d)` in `r^N − t^N`, for monic `r`, `t` of degree `d` that
agree above degree `m`, is `N` times the coefficient of `X^m` in `r − t`. -/
theorem pow_sub_pow_coeff (r t : Polynomial K) (hr : r.Monic) (ht : t.Monic) {d m N : ℕ}
    (hrd : r.natDegree = d) (htd : t.natDegree = d) (hm : (r - t).natDegree ≤ m) :
    (r ^ N - t ^ N).coeff (m + (N - 1) * d) = (r - t).coeff m * N := by
  have hterm : ∀ j ∈ Finset.range N, (r ^ j * t ^ (N - 1 - j)).Monic ∧
      (r ^ j * t ^ (N - 1 - j)).natDegree = (N - 1) * d := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    refine ⟨(hr.pow j).mul (ht.pow _), ?_⟩
    rw [(hr.pow j).natDegree_mul (ht.pow _), hr.natDegree_pow, ht.natDegree_pow, hrd, htd,
      ← add_mul]
    congr 1
    omega
  rw [← geom_sum₂_mul r t N, mul_comm,
    Polynomial.coeff_mul_add_eq_of_natDegree_le hm
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => (hterm j hj).2.le)]
  congr 1
  rw [Polynomial.finsetSum_coeff, Finset.sum_congr rfl (g := fun _ => (1 : K)), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one]
  intro j hj
  rw [← (hterm j hj).2]
  exact (hterm j hj).1.coeff_natDegree

/-- `monicRoot`'s fold step. -/
def mrStep (N d : ℕ) (p r : Poly K) (i : ℕ) : Poly K :=
  r + C ((p - r ^ N).coeff (N * d - (i + 1)) / (N : K)) * X ^ (d - (i + 1))

theorem monicRoot_eq (N : ℕ) (p : Poly K) : monicRoot N p =
    if N = 0 then none else if p.natDegree % N ≠ 0 then none else
    if (List.range (p.natDegree / N)).foldl (mrStep N (p.natDegree / N) p)
        (X ^ (p.natDegree / N)) ^ N = p
    then some ((List.range (p.natDegree / N)).foldl (mrStep N (p.natDegree / N) p)
        (X ^ (p.natDegree / N)))
    else none := rfl

/-- The fold invariant: after `i` steps the coefficients of degree `≥ d − i` are `r`'s and the
others vanish. -/
theorem monicRoot_fold_inv [CharZero K] {N : ℕ} (hN : 0 < N) (r : Poly K) (hr : r.monic = true)
    (i : ℕ) (hi : i ≤ r.natDegree) (k : ℕ) :
    ((List.range i).foldl (mrStep N r.natDegree (r ^ N)) (X ^ r.natDegree)).toPoly.coeff k =
      if r.natDegree - i ≤ k then r.toPoly.coeff k else 0 := by
  have hR : r.toPoly.Monic := (monic_toPoly_iff r).mp hr
  set d := r.natDegree with hd
  have hdR : r.toPoly.natDegree = d := (natDegree_toPoly r).symm
  induction i generalizing k with
  | zero =>
    rw [List.range_zero, List.foldl_nil, toPoly_pow, X_toPoly, Polynomial.coeff_X_pow]
    simp only [Nat.sub_zero]
    by_cases hk : k = d
    · subst hk; rw [ite_eq_left rfl, ite_eq_left le_rfl, ← hdR, hR.coeff_natDegree]
    · rw [ite_eq_right hk]
      split_ifs with h
      · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · rfl
  | succ i ih =>
    have ih' := fun k => ih k (by omega)
    set T := (List.range i).foldl (mrStep N d (r ^ N)) (X ^ d) with hT
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← hT]
    -- `T` is monic of degree `d`, and agrees with `r` above `m = d − (i+1)`
    set m := d - (i + 1) with hm
    have hTd : T.toPoly.natDegree = d := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro k hk
        rw [ih', ite_eq_left (by omega)]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [ih', ite_eq_left (by omega), ← hdR, hR.coeff_natDegree]; exact one_ne_zero
    have hTm : T.toPoly.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hTd, ih', ite_eq_left (by omega), ← hdR,
        hR.coeff_natDegree]
    have hRT : (r.toPoly - T.toPoly).natDegree ≤ m := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [Polynomial.coeff_sub, ih', ite_eq_left (by omega), sub_self]
    have hc := pow_sub_pow_coeff (N := N) _ _ hR hTm hdR hTd hRT
    have hcm : (r.toPoly - T.toPoly).coeff m = r.toPoly.coeff m := by
      rw [Polynomial.coeff_sub, ih' m, ite_eq_right (by omega), sub_zero]
    rw [hcm] at hc
    have hidx : N * d - (i + 1) = m + (N - 1) * d := by
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [add_mul, one_mul, Nat.add_sub_cancel]
      omega
    have hNK : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mrStep, toPoly_add, toPoly_mul, C_toPoly, toPoly_pow, X_toPoly, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, coeff_toPoly, toPoly_sub, toPoly_pow, toPoly_pow, hidx, hc,
      mul_div_cancel_right₀ _ hNK, ih']
    by_cases hk : k = m
    · subst hk; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left le_rfl, zero_add]
    · rw [ite_eq_right hk, add_zero]
      split_ifs <;> first | rfl | omega

/-- After `d` steps the fold is `r`. -/
theorem monicRoot_fold [CharZero K] {N : ℕ} (hN : 0 < N) (r : Poly K) (hr : r.monic = true) :
    (List.range r.natDegree).foldl (mrStep N r.natDegree (r ^ N)) (X ^ r.natDegree) = r := by
  apply toPoly_injective
  ext k
  rw [monicRoot_fold_inv hN r hr _ le_rfl, ite_eq_left (by omega)]

/-- **R1a. `monicRoot` is sound**: its answer is an `N`-th root (it is checked, `r^N = p`). -/
theorem monicRoot_spec {N : ℕ} {p r : Poly K} (h : monicRoot N p = some r) : r ^ N = p := by
  rw [monicRoot_eq] at h
  split_ifs at h with h1 h2 h3
  cases h
  exact h3

/-- **R1b. `monicRoot` is complete** in characteristic 0: the `N`-th power of a monic polynomial
gives back that polynomial. (`0 < N` and monicity are needed: `monicRoot 0 _ = none`, and a
non-monic power is refused; both are `#guard`ed below.) -/
theorem monicRoot_complete [CharZero K] (N : ℕ) (hN : 0 < N) (r : Poly K) (hr : r.monic = true) :
    monicRoot N (r ^ N) = some r := by
  have hdeg : (r ^ N).natDegree = N * r.natDegree := by
    rw [natDegree_toPoly, natDegree_toPoly, toPoly_pow,
      ((monic_toPoly_iff r).mp hr).natDegree_pow]
  have hdiv : N * r.natDegree / N = r.natDegree := Nat.mul_div_cancel_left _ hN
  rw [monicRoot_eq, hdeg, hdiv, ite_eq_right (by omega), ite_eq_right (by simp), monicRoot_fold hN r hr,
    ite_eq_left rfl]

/-- A reduced fraction from a reduced pair, identified by its value (`Frac.toRF_injective`). -/
theorem Frac.eq_of_toRF {f : Frac K} {n d : Poly K} (hd : d ≠ 0) (hm : d.monic = true)
    (hcop : IsCoprime n.toPoly d.toPoly)
    (h : Frac.toRF f = algebraMap (Polynomial K) (RatFunc K) n.toPoly /
      algebraMap (Polynomial K) (RatFunc K) d.toPoly) :
    f.1.num = n ∧ f.1.den = d := by
  have : f = ⟨⟨n, d, hd⟩, hm, Poly.gcdMonic_eq_one_of_isCoprime hcop⟩ :=
    Frac.toRF_injective (h.trans rfl)
  subst this
  exact ⟨rfl, rfl⟩

/-- **R1c. The reduced form of a power** is the power of the reduced form. -/
theorem Frac.pow_num_den (z : Frac K) (N : ℕ) :
    (z ^ N).1.num = z.1.num ^ N ∧ (z ^ N).1.den = z.1.den ^ N := by
  have hM : (z.1.den ^ N).toPoly.Monic := by
    rw [toPoly_pow]; exact ((monic_toPoly_iff _).mp z.2.1).pow N
  refine Frac.eq_of_toRF (fun h0 => hM.ne_zero (by rw [h0, toPoly_zero]))
    ((monic_toPoly_iff _).mpr hM) ?_ ?_
  · rw [toPoly_pow, toPoly_pow]
    exact (Poly.isCoprime_of_gcdMonic_eq_one z.2.2).pow
  · rw [← Frac.toRFHom_apply, map_pow, Frac.toRFHom_apply, toPoly_pow, toPoly_pow, map_pow,
      map_pow, ← div_pow]
    rfl

/-- **R1d. The reduced form of a nonzero constant multiple** scales the numerator only. -/
theorem Frac.cst_mul_num_den {c : K} (hc : c ≠ 0) (u : Frac K) :
    (Frac.cst c * u).1.num = C c * u.1.num ∧ (Frac.cst c * u).1.den = u.1.den := by
  refine Frac.eq_of_toRF u.1.den_ne_zero u.2.1 ?_ ?_
  · rw [toPoly_mul, C_toPoly, isCoprime_mul_unit_left_left
      (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc))]
    exact Poly.isCoprime_of_gcdMonic_eq_one u.2.2
  · rw [Frac.toRF_mul, Frac.toRF_cst, toPoly_mul, C_toPoly, map_mul, RatFunc.algebraMap_C,
      mul_div_assoc]
    rfl

/-- **R1e. `rootFrac` is complete relative to its `base`**, for allowed constants `A`. -/
theorem rootFrac_complete [CharZero K] (N : ℕ) (hN : 0 < N) (base : K → Option K) (A : K → Prop)
    (hbase : ∀ a : K, a ≠ 0 → (∃ y c, A c ∧ c ≠ 0 ∧ y ^ N = c * a) →
      ∃ y, base a = some y ∧ ∃ c, A c ∧ c ≠ 0 ∧ y ^ N = c * a)
    (u : Frac K) (hu : u ≠ 0)
    (h : ∃ (z : Frac K) (c : K), A c ∧ c ≠ 0 ∧ z ^ N = Frac.cst c * u) :
    ∃ z, rootFrac N base u = some z ∧ ∃ c, A c ∧ c ≠ 0 ∧ z ^ N = Frac.cst c * u := by
  obtain ⟨z, c, hAc, hc, hz⟩ := h
  have hnum := (Frac.pow_num_den z N).1
  have hden := (Frac.pow_num_den z N).2
  rw [hz, (Frac.cst_mul_num_den hc u).1] at hnum
  rw [hz, (Frac.cst_mul_num_den hc u).2] at hden
  -- `num u ≠ 0`, and the leading coefficients
  have hval : Frac.toRF u = algebraMap (Polynomial K) (RatFunc K) u.1.num.toPoly /
      algebraMap (Polynomial K) (RatFunc K) u.1.den.toPoly := rfl
  have hu0 : u.1.num ≠ 0 := by
    intro h0
    apply hu
    apply Frac.toRF_injective
    rw [hval, h0, toPoly_zero, map_zero, zero_div, Frac.toRF_zero]
  have hU0 : u.1.num.toPoly ≠ 0 := fun h0 => hu0 ((toPoly_eq_zero_iff _).mp h0)
  set lc := u.1.num.leadingCoeff with hlc_def
  have hlc : lc ≠ 0 := by
    rw [hlc_def, leadingCoeff_toPoly]; exact Polynomial.leadingCoeff_ne_zero.mpr hU0
  have hA : z.1.num.toPoly ^ N = Polynomial.C c * u.1.num.toPoly := by
    rw [← toPoly_pow, ← hnum, toPoly_mul, C_toPoly]
  set la := z.1.num.leadingCoeff with hla_def
  have hlalc : la ^ N = c * lc := by
    have := congrArg Polynomial.leadingCoeff hA
    rwa [Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      ← leadingCoeff_toPoly, ← leadingCoeff_toPoly] at this
  have hla : la ≠ 0 := fun h0 => by
    rw [h0, zero_pow hN.ne', eq_comm] at hlalc
    exact mul_ne_zero hc hlc hlalc
  -- the monic root of the numerator
  set a' : Poly K := C la⁻¹ * z.1.num with ha'
  have ha'm : a'.monic = true := by
    rw [monic_toPoly_iff, ha', toPoly_mul, C_toPoly]
    exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
      (by rw [← leadingCoeff_toPoly]; exact inv_mul_cancel₀ hla)
  have ha'N : a' ^ N = C lc⁻¹ * u.1.num := by
    apply toPoly_injective
    rw [toPoly_pow, ha', toPoly_mul, toPoly_mul, C_toPoly, C_toPoly, mul_pow, hA, ← mul_assoc,
      ← map_pow, ← map_mul, inv_pow, hlalc, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  have hmn : monicRoot N (C lc⁻¹ * u.1.num) = some a' := by
    rw [← ha'N]; exact monicRoot_complete N hN a' ha'm
  have hmd : monicRoot N u.1.den = some z.1.den := by
    rw [hden]; exact monicRoot_complete N hN _ z.2.1
  obtain ⟨s, hs, c', hAc', hc', hsN⟩ := hbase lc hlc ⟨la, c, hAc, hc, hlalc⟩
  refine ⟨Frac.cst s * Run.ofP a' / Run.ofP z.1.den, ?_, c', hAc', hc', ?_⟩
  · simp only [rootFrac, hu0, ↓reduceIte, ← hlc_def, hmd, hmn, hs]
  · apply Frac.toRF_injective
    have hLC : RatFunc.C lc * RatFunc.C lc⁻¹ = (1 : RatFunc K) := by
      rw [← map_mul, mul_inv_cancel₀ hlc, map_one]
    have hP1 : algebraMap (Polynomial K) (RatFunc K) a'.toPoly ^ N =
        algebraMap (Polynomial K) (RatFunc K) (C lc⁻¹ * u.1.num).toPoly := by
      rw [← map_pow, ← toPoly_pow, ha'N]
    have hP2 : algebraMap (Polynomial K) (RatFunc K) z.1.den.toPoly ^ N =
        algebraMap (Polynomial K) (RatFunc K) u.1.den.toPoly := by
      rw [← map_pow, ← toPoly_pow, ← hden]
    have hS : RatFunc.C s ^ N = RatFunc.C c' * RatFunc.C lc := by
      rw [← map_pow, hsN, map_mul]
    rw [← Frac.toRFHom_apply, map_pow, Frac.toRFHom_apply, Frac.toRF_div, Frac.toRF_mul,
      Frac.toRF_cst, Run.toRF_ofP, Run.toRF_ofP, div_pow, mul_pow, hP1, hP2, hS, Frac.toRF_mul,
      Frac.toRF_cst, hval, toPoly_mul, C_toPoly, map_mul, RatFunc.algebraMap_C]
    linear_combination (RatFunc.C c' * algebraMap (Polynomial K) (RatFunc K) u.1.num.toPoly /
      algebraMap (Polynomial K) (RatFunc K) u.1.den.toPoly) * hLC

/-- **R1f. The level step** (proved: `ofL`, `ofL0` are the identity). -/
theorem ofL_mul' {k : ℕ} (a b : Lvl (k + 1)) : ofL (a * b) = ofL a * ofL b := rfl
theorem ofL_pow' {k : ℕ} (a : Lvl (k + 1)) (N : ℕ) : ofL (a ^ N) = ofL a ^ N := rfl
theorem ofL_ratCast' {k : ℕ} (q : ℚ) : ofL ((q : Lvl (k + 1))) = Frac.cst (q : Lvl k) := rfl
theorem ofL0_mul' (a b : Lvl 0) : ofL0 (a * b) = ofL0 a * ofL0 b := rfl
theorem ofL0_pow' (a : Lvl 0) (N : ℕ) : ofL0 (a ^ N) = ofL0 a ^ N := rfl
theorem ofL0_ratCast' (q : ℚ) : ofL0 ((q : Lvl 0)) = Frac.cst q := rfl

/-- **R1g. Level 0's `base` discharges R1e's `hbase`** (proved). `NthRootComplete` asks for a root
of `c·u` for **some** `c ∈ ℚ*`, so at level 0 (`K = ℚ`) the leading coefficient `a` is absorbed by
the constant: `y = 1`, `c = a⁻¹`. No `N`-th root in `ℚ` is ever extracted, at any level: at level
`k+1` the constants are again arbitrary nonzero rationals, handled by the level-`k` call. -/
theorem base0_hbase (N : ℕ) : ∀ a : ℚ, a ≠ 0 →
    (∃ (y c : ℚ), (fun _ => True) c ∧ c ≠ 0 ∧ y ^ N = c * a) →
    ∃ y, (fun _ => some 1 : ℚ → Option ℚ) a = some y ∧
      ∃ c : ℚ, (fun _ => True) c ∧ c ≠ 0 ∧ y ^ N = c * a := by
  intro a ha _
  exact ⟨1, rfl, a⁻¹, trivial, inv_ne_zero ha, by simp [inv_mul_cancel₀ ha]⟩

/-- **R1. Root extraction is complete** (the signed-off statement), from R1e by induction on the
level, with R1f for the transfer. -/
theorem nthRootC_complete : NthRootComplete := by
  intro k
  induction k with
  | zero =>
    intro N u hN hu ⟨z, c, hc, hz⟩
    have hz' : ofL0 z ^ N = Frac.cst (c : ℚ) * ofL0 u := by
      rw [← ofL0_pow', ← ofL0_ratCast', ← ofL0_mul', hz]
    obtain ⟨w, hw, c', -, hc', hw'⟩ := rootFrac_complete N hN (fun _ => some 1) (fun _ => True)
      (base0_hbase N) (ofL0 u) hu ⟨ofL0 z, c, trivial, hc, hz'⟩
    refine ⟨toL0 w, ?_, c', hc', ?_⟩
    · change (rootFrac N (fun _ => some 1) (ofL0 u)).map toL0 = _
      rw [hw, Option.map_some]
    · change ofL0 (toL0 w ^ N) = ofL0 ((c' : Lvl 0) * u)
      rw [ofL0_mul', ofL0_ratCast']
      exact hw'
  | succ k ih =>
    intro N u hN hu ⟨z, c, hc, hz⟩
    have hz' : ofL z ^ N = Frac.cst ((c : ℚ) : Lvl k) * ofL u := by
      rw [← ofL_pow', ← ofL_ratCast', ← ofL_mul', hz]
    have hbase : ∀ a : Lvl k, a ≠ 0 →
        (∃ y c, (fun c : Lvl k => ∃ q : ℚ, q ≠ 0 ∧ (q : Lvl k) = c) c ∧ c ≠ 0 ∧
          y ^ N = c * a) →
        ∃ y, nthRootC k N a = some y ∧ ∃ c, (fun c : Lvl k => ∃ q : ℚ, q ≠ 0 ∧ (q : Lvl k) = c) c ∧
          c ≠ 0 ∧ y ^ N = c * a := by
      rintro a ha ⟨y, _, ⟨q, hq, rfl⟩, -, hy⟩
      obtain ⟨y', hy', q', hq', hy''⟩ := ih N a hN ha ⟨y, q, hq, hy⟩
      exact ⟨y', hy', q', ⟨q', hq', rfl⟩, Rat.cast_ne_zero.mpr hq', hy''⟩
    obtain ⟨w, hw, _, ⟨q, hq, rfl⟩, -, hw'⟩ := rootFrac_complete N hN (nthRootC k N)
      (fun c : Lvl k => ∃ q : ℚ, q ≠ 0 ∧ (q : Lvl k) = c) hbase (ofL u) hu
      ⟨ofL z, (c : Lvl k), ⟨c, hc, rfl⟩, Rat.cast_ne_zero.mpr hc, hz'⟩
    refine ⟨toL w, ?_, q, hq, ?_⟩
    · change (rootFrac N (nthRootC k N) (ofL u)).map toL = _
      rw [hw, Option.map_some]
    · change ofL (toL w ^ N) = ofL ((q : Lvl (k + 1)) * u)
      rw [ofL_mul', ofL_ratCast']
      exact hw'

end Risch.B1
