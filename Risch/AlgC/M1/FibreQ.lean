import Risch.AlgC.M1.FibreProof

/-!
# ADR 0054 stage M1c: the unramified fibre over a rational point (`deg π = 1`)

`π = x − a`, `T(a) ≠ 0`: the places are the monic irreducible factors `g` of `Yⁿ − T(a)` over `ℚ`
(F1's `factorQ`; squarefree, so each once): a linear `g` keeps `μ = π` with `y(0)` its root, any
other `g` has `μ = g`, `x(0) = a`, `y(0) = z`. The separators are the factors themselves
(`checkFibre_fibreQ`).
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial

local notation "tp" => CPolynomial.toPoly

lemma eval_toPoly (p : PQ) (x : ℚ) : p.eval x = (tp p).eval x := by
  rw [CPolynomial.eval_eq_sum_support, CPolynomial.support_toPoly, Polynomial.eval_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun i _ => by rw [CPolynomial.coeff_toPoly]

/-- A monic `π` of degree `≤ 1` that is irreducible is `x − a`, `a = −π₀`. -/
lemma toPoly_lin {π : PQ} (hπ : π.leadingCoeff = 1) (hirr : Irreducible (tp π)) (h1 : π.natDegree ≤ 1) :
    tp π = X - Polynomial.C (-π.coeff 0) ∧ π.natDegree = 1 := by
  have hm := monic_of_lc hπ
  have hd : (tp π).natDegree = 1 := by
    have := hirr.natDegree_pos; rw [CPolynomial.natDegree_toPoly] at h1; omega
  refine ⟨?_, by rw [CPolynomial.natDegree_toPoly]; exact hd⟩
  rw [hm.eq_X_add_C hd, Polynomial.C_neg, sub_neg_eq_add, CPolynomial.coeff_toPoly]

lemma mod_lin_eq_zero {π T : PQ} (hπ : π.leadingCoeff = 1) (hirr : Irreducible (tp π)) (h1 : π.natDegree ≤ 1) :
    T % π = 0 ↔ T.eval (-π.coeff 0) = 0 := by
  obtain ⟨hlin, -⟩ := toPoly_lin hπ hirr h1
  rw [← CPolynomial.toPoly_injective.eq_iff, CPolynomial.toPoly_zero, toPoly_mod_monic (monic_of_lc hπ), hlin,
    Polynomial.mod_X_sub_C_eq_C_eval, Polynomial.C_eq_zero, eval_toPoly]

variable {μ : PQ}

lemma unramVal_coordsQ (n : ℕ) (A B : Kμ μ) (g : PQ) (hg : g.natDegree < n) :
    unramVal n A B (coordsQ n g) = Polynomial.aeval B (tp g) := by
  rw [unramVal, Polynomial.aeval_eq_sum_range' (n := n) (by rw [← CPolynomial.natDegree_toPoly]; exact hg)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coordsQ, lget_map_range _ (Finset.mem_range.1 hk), Risch.NumField.toPoly_pC, Polynomial.aeval_C, CPolynomial.coeff_toPoly,
    Algebra.smul_def]

/-- The place of a factor `g` over `π = x − a` (as `fibreQ` builds it). -/
abbrev wQ (C : Curve) (T π g : PQ) : PlaceW :=
  if g.natDegree ≤ 1 then unramW C T π π pX (pC (-g.coeff 0)) ((List.range C.n).map fun i => if i = 0 then pX else 0)
  else unramW C T π g (pC (-π.coeff 0)) pX ((List.range C.n).map fun i => if i = 1 then 1 else 0)

lemma fibreQ_eq (C : Curve) (T π : PQ) :
    fibreQ C T π = ⟨π, ((factorQ (pX ^ C.n - pC (T.eval (-π.coeff 0)))).map (·.1)).map (wQ C T π),
      sepsOf (((factorQ (pX ^ C.n - pC (T.eval (-π.coeff 0)))).map (·.1)).map (coordsQ C.n))⟩ := rfl

/-- **The place of a factor passes**, with `deg μ = deg g` and `g(y(0)) = 0`. -/
lemma placeQ_spec {C : Curve} {T : PQ} (hT : superF C = some T) (π : PQ) (hπ : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) (h1 : π.natDegree ≤ 1) (g : PQ) (hg : g.leadingCoeff = 1)
    (hgirr : Irreducible (tp g)) (hgK : tp g ∣ X ^ C.n - Polynomial.C ((tp T).eval (-π.coeff 0)))
    (hc : (tp T).eval (-π.coeff 0) ≠ 0) :
    ∃ μ A B : PQ, ∃ rg : List PQ, wQ C T π g = unramW C T π μ A B rg ∧
      checkPlace C (powB C.n) π (unramW C T π μ A B rg) = true ∧ μ.natDegree = g.natDegree ∧
      (tp μ).Monic ∧ Irreducible (tp μ) ∧ Polynomial.aeval (ev μ B) (tp g) = 0 := by
  classical
  obtain ⟨hlin, hdπ⟩ := toPoly_lin hπ hπirr h1
  set a := -π.coeff 0 with ha
  set c := (tp T).eval a with hcdef
  have hgm := monic_of_lc hg
  have hπm := monic_of_lc hπ
  have hπ' : Polynomial.derivative (tp π) = 1 := by rw [hlin, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero]
  have hn2 : 2 ≤ C.n := by
    obtain ⟨hV, -, -⟩ := superF_valid hT
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  -- a root of `g` is a root of `Yⁿ − c`
  have hroot : ∀ {K : Type} [CommRing K] [Algebra ℚ K] (β : K), Polynomial.aeval β (tp g) = 0 →
      β ^ C.n = algebraMap ℚ K c := by
    intro K _ _ β hβ
    obtain ⟨q, hq⟩ := hgK
    have := congrArg (Polynomial.aeval β) hq
    rw [map_mul, hβ, zero_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact sub_eq_zero.1 this
  have hca : ∀ {ν : PQ} (A' : Kμ ν), A' = algebraMap ℚ (Kμ ν) a →
      Polynomial.aeval A' (tp T) = algebraMap ℚ (Kμ ν) c := by
    intro ν A' hA'
    rw [hA', Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  have hπa : ∀ {ν : PQ} (A' : Kμ ν), A' = algebraMap ℚ (Kμ ν) a → Polynomial.aeval A' (tp π) = 0 := by
    intro ν A' hA'
    rw [hA', Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hlin, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, map_zero]
  have hπx : ∀ {K : Type} [CommRing K] [Algebra ℚ K] (x : K),
      Polynomial.aeval x (tp π) = x - algebraMap ℚ K a := by
    intro K _ _ x
    rw [hlin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  by_cases hg1 : g.natDegree ≤ 1
  · -- a linear factor `Y + g₀`: `μ = π`, `y(0) = −g₀`
    obtain ⟨hglin, hdg⟩ := toPoly_lin hg hgirr hg1
    have : Fact (Irreducible (tp π)) := ⟨hπirr⟩
    have : CharZero (Kμ π) := algebraRat.charZero _
    have hθ : ev π pX = algebraMap ℚ (Kμ π) a := by
      have h := (aeval_ev_pX (μ := π) π).trans (ev_self π)
      rw [hπx] at h
      exact sub_eq_zero.1 h
    set b := -g.coeff 0 with hb
    have hbg : Polynomial.aeval (algebraMap ℚ (Kμ π) b) (tp g) = 0 := by
      rw [hglin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_self]
    have hbn := hroot _ hbg
    have hb0 : algebraMap ℚ (Kμ π) b ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hbn
      exact hc ((algebraMap ℚ (Kμ π)).injective (hbn.symm.trans (map_zero _).symm))
    refine ⟨π, pX, pC b, (List.range C.n).map fun i => if i = 0 then pX else 0,
      (by simp only [wQ, if_pos hg1] <;> rfl), ?_, by rw [hdπ, hdg], hπm, hπirr, by rw [ev_pC]; exact hbg⟩
    refine checkPlace_unramW hT π π pX (pC b) _ hπ hπirr hπ hπirr (hπa _ hθ)
      (by rw [hπ', map_one]; exact one_ne_zero) (by rw [ev_pC]; exact hbn.trans (hca _ hθ).symm) (by rw [ev_pC]; exact hb0) ?_
    rw [Finset.sum_eq_single 0]
    · rw [lget_map_range _ (by omega), if_pos rfl, pow_zero, mul_one]
      erw [aeval_ev_pX (μ := π) pX]
    · intro k hk hk0
      rw [lget_map_range _ (Finset.mem_range.1 hk), if_neg hk0, CPolynomial.toPoly_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · -- a factor of degree `≥ 2`: `μ = g`, `x(0) = a`, `y(0) = z`
    have : Fact (Irreducible (tp g)) := ⟨hgirr⟩
    have : CharZero (Kμ g) := algebraRat.charZero _
    have hθg : Polynomial.aeval (ev g pX) (tp g) = 0 := (aeval_ev_pX g).trans (ev_self g)
    have hθn := hroot _ hθg
    have hθ0 : ev g pX ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hθn
      exact hc ((algebraMap ℚ (Kμ g)).injective (hθn.symm.trans (map_zero _).symm))
    refine ⟨g, pC a, pX, (List.range C.n).map fun i => if i = 1 then 1 else 0,
      (by simp only [wQ, if_neg hg1] <;> rfl), ?_, rfl, hgm, hgirr, hθg⟩
    refine checkPlace_unramW hT π g (pC a) pX _ hπ hπirr hg hgirr (hπa _ (ev_pC (μ := g) a))
      (by rw [hπ', map_one]; exact one_ne_zero) (hθn.trans (hca _ (ev_pC (μ := g) a)).symm) hθ0 ?_
    rw [Finset.sum_eq_single 1]
    · rw [lget_map_range _ (by omega), if_pos rfl, pow_one, CPolynomial.toPoly_one, map_one, one_mul]
    · intro k hk hk1
      rw [lget_map_range _ (Finset.mem_range.1 hk), if_neg hk1, CPolynomial.toPoly_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end Risch.AlgC.M1
