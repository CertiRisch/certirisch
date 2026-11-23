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
abbrev wQ (C : Curve) (T π g : PQ) (N : ℕ := finN) : PlaceW :=
  if g.natDegree ≤ 1 then unramW C T π π pX (pC (-g.coeff 0)) ((List.range C.n).map fun i => if i = 0 then pX else 0) N
  else unramW C T π g (pC (-π.coeff 0)) pX ((List.range C.n).map fun i => if i = 1 then 1 else 0) N

lemma fibreQ_eq (C : Curve) (T π : PQ) (N : ℕ) :
    fibreQ C T π N = ⟨π, ((factorQ (pX ^ C.n - pC (T.eval (-π.coeff 0)))).map (·.1)).map (fun g => wQ C T π g N),
      sepsOf (((factorQ (pX ^ C.n - pC (T.eval (-π.coeff 0)))).map (·.1)).map (coordsQ C.n))⟩ := rfl

/-- **The place of a factor passes**, with `deg μ = deg g` and `g(y(0)) = 0`. -/
lemma placeQ_spec {C : Curve} {T : PQ} (hT : superF C = some T) (π : PQ) (hπ : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) (h1 : π.natDegree ≤ 1) (g : PQ) (hg : g.leadingCoeff = 1)
    (hgirr : Irreducible (tp g)) (hgK : tp g ∣ X ^ C.n - Polynomial.C ((tp T).eval (-π.coeff 0)))
    (hc : (tp T).eval (-π.coeff 0) ≠ 0) (N : ℕ) (hN : 2 ≤ N) :
    ∃ μ A B : PQ, ∃ rg : List PQ, wQ C T π g N = unramW C T π μ A B rg N ∧
      checkPlace C (powB C.n) π (unramW C T π μ A B rg N) = true ∧ μ.natDegree = g.natDegree ∧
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
    refine checkPlace_unramWN hT π π pX (pC b) _ N hN hπ hπirr hπ hπirr (hπa _ hθ)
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
    refine checkPlace_unramWN hT π g (pC a) pX _ N hN hπ hπirr hg hgirr (hπa _ (ev_pC (μ := g) a))
      (by rw [hπ', map_one]; exact one_ne_zero) (hθn.trans (hca _ (ev_pC (μ := g) a)).symm) hθ0 ?_
    rw [Finset.sum_eq_single 1]
    · rw [lget_map_range _ (by omega), if_pos rfl, pow_one, CPolynomial.toPoly_one, map_one, one_mul]
    · intro k hk hk1
      rw [lget_map_range _ (Finset.mem_range.1 hk), if_neg hk1, CPolynomial.toPoly_zero, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- `Yⁿ − c` as a `ℚ[X]`. -/
lemma toPoly_kummerQ (n : ℕ) (c : ℚ) : tp (pX ^ n - pC c) = X ^ n - Polynomial.C c := by
  rw [CPolynomial.toPoly_sub, CPolynomial.toPoly_pow, Risch.NumField.toPoly_pC, show tp pX = X from CPolynomial.X_toPoly]

/-- **M1c, `deg π = 1`: the fibre passes `checkFibre`.** -/
theorem checkFibre_fibreQ {C : Curve} {T : PQ} (hT : superF C = some T) (π : PQ) (hπ : π.leadingCoeff = 1)
    (hπirr : Irreducible (tp π)) (h1 : π.natDegree ≤ 1) (hπT : ¬ T % π = 0) (N : ℕ) (hN : 2 ≤ N) :
    checkFibre C (powB C.n) (fibreQ C T π N) = true := by
  classical
  rw [mod_lin_eq_zero hπ hπirr h1] at hπT
  have hdπ := (toPoly_lin hπ hπirr h1).2
  have hn2 : 2 ≤ C.n := by
    obtain ⟨hV, -, -⟩ := superF_valid hT
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.1
  rw [fibreQ_eq]
  have hKt := toPoly_kummerQ C.n (T.eval (-π.coeff 0))
  set K := pX ^ C.n - pC (T.eval (-π.coeff 0)) with hK
  rw [eval_toPoly] at hKt hπT
  set c := (tp T).eval (-π.coeff 0) with hcdef
  have hKm : (tp K).Monic := by rw [hKt]; exact Polynomial.monic_X_pow_sub_C c (by omega)
  have hK0 : K ≠ 0 := fun h => by
    rw [h, CPolynomial.toPoly_zero] at hKm; exact hKm.ne_zero rfl
  obtain ⟨hexp, hnd, hmem⟩ := factorQ_spec K hK0
  rw [CPolynomial.leadingCoeff_toPoly, hKm.leadingCoeff] at hexp
  set L := factorQ K with hL
  have hprod : tp K = (L.map fun qe => tp qe.1 ^ qe.2).prod := by
    conv_lhs => rw [← hexp]
    rw [expandF, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul, Risch.Poly.toPoly_list_prod,
      List.map_map]
    exact congrArg List.prod (List.map_congr_left fun qe _ => CPolynomial.toPoly_pow _ _)
  have hsq : Squarefree (tp K) := by
    rw [hKt]; exact (Polynomial.separable_X_pow_sub_C c (by norm_cast; omega) hπT).squarefree
  have hdvdK : ∀ qe ∈ L, tp qe.1 ^ qe.2 ∣ tp K := fun qe hqe => by
    rw [hprod]; exact List.dvd_prod (List.mem_map_of_mem hqe)
  have he1 : ∀ qe ∈ L, qe.2 = 1 := by
    intro qe hqe
    obtain ⟨-, hirr, he⟩ := hmem qe hqe
    by_contra hne
    have h2 : tp qe.1 * tp qe.1 ∣ tp K :=
      (by rw [← sq]; exact pow_dvd_pow _ (by omega) : tp qe.1 * tp qe.1 ∣ tp qe.1 ^ qe.2).trans (hdvdK qe hqe)
    exact hirr.not_isUnit (hsq _ h2)
  have hgK : ∀ qe ∈ L, tp qe.1 ∣ X ^ C.n - Polynomial.C c := fun qe hqe => by
    rw [← hKt]; exact (dvd_pow_self _ (by have := (hmem qe hqe).2.2; omega)).trans (hdvdK qe hqe)
  have hdeg : (L.map fun qe => qe.1.natDegree).sum = C.n := by
    have h := congrArg Polynomial.natDegree hprod
    rw [hKt, Polynomial.natDegree_X_pow_sub_C, ← Multiset.prod_coe,
      Polynomial.natDegree_multiset_prod_of_monic _ (fun f hf => ?_), Multiset.map_coe, Multiset.sum_coe, List.map_map] at h
    · rw [h]
      exact congrArg List.sum (List.map_congr_left fun qe hqe => by
        simp only [Function.comp, (monic_of_lc (hmem qe hqe).1).natDegree_pow, he1 qe hqe, one_mul,
          CPolynomial.natDegree_toPoly])
    · obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hf)
      exact (monic_of_lc (hmem qe hqe).1).pow _
  set gs := L.map (·.1) with hgs
  have hgs_mem : ∀ g ∈ gs, g.leadingCoeff = 1 ∧ Irreducible (tp g) ∧ tp g ∣ X ^ C.n - Polynomial.C c := by
    intro g hg
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hg
    exact ⟨(hmem qe hqe).1, (hmem qe hqe).2.1, hgK qe hqe⟩
  have hspec : ∀ g ∈ gs, ∃ μ A B : PQ, ∃ rg : List PQ, wQ C T π g N = unramW C T π μ A B rg N ∧
      checkPlace C (powB C.n) π (unramW C T π μ A B rg N) = true ∧ μ.natDegree = g.natDegree ∧
      (tp μ).Monic ∧ Irreducible (tp μ) ∧ Polynomial.aeval (ev μ B) (tp g) = 0 := fun g hg =>
    placeQ_spec hT π hπ hπirr h1 g (hgs_mem g hg).1 (hgs_mem g hg).2.1 (hgs_mem g hg).2.2 hπT N hN
  refine checkFibre_of_parts C (powB C.n) π (gs.map (fun g => wQ C T π g N)) (gs.map (coordsQ C.n)) (by simp) ?_ ?_ ?_
  · intro w hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hw
    obtain ⟨μ, A, B, rg, heq, hchk, -⟩ := hspec g hg
    rw [heq, hdπ, Nat.mod_one]; exact ⟨hchk, rfl⟩
  · rw [List.map_map, ← hdeg, hgs, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun qe hqe => by
      obtain ⟨μ, A, B, rg, heq, -, hμd, -⟩ := hspec qe.1 (List.mem_map_of_mem hqe)
      simp only [Function.comp, heq, hdπ, Nat.div_one, hμd, one_mul])
  · intro i j hij hj
    simp only [List.length_map] at hj
    have hi : i < gs.length := by omega
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj),
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map (fun g => wQ C T π g N), List.getElem_map (fun g => wQ C T π g N), List.getElem_map (coordsQ C.n)]
    obtain ⟨hgi1, hgii, hgiK⟩ := hgs_mem _ (List.getElem_mem hi)
    obtain ⟨hgj1, hgji, hgjK⟩ := hgs_mem _ (List.getElem_mem hj)
    obtain ⟨μi, Ai, Bi, rgi, heqi, -, -, hμim, hμii, hBi⟩ := hspec _ (List.getElem_mem hi)
    obtain ⟨μj, Aj, Bj, rgj, heqj, -, -, hμjm, hμji, hBj⟩ := hspec _ (List.getElem_mem hj)
    have hcop : IsCoprime (tp gs[i]) (tp gs[j]) := by
      refine (hgii.coprime_iff_not_dvd).2 fun hd => ?_
      have := Polynomial.eq_of_monic_of_associated (monic_of_lc hgi1) (monic_of_lc hgj1) (hgii.associated_of_dvd hgji hd)
      have := (hnd.getElem_inj_iff).1 (CPolynomial.toPoly_injective this)
      omega
    have hdi : gs[i].natDegree < C.n := by
      have hm := (monic_of_lc hgi1).mul (monic_of_lc hgj1)
      have hle := Polynomial.natDegree_le_of_dvd (hcop.mul_dvd hgiK hgjK) (Polynomial.X_pow_sub_C_ne_zero (by omega) c)
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_mul (monic_of_lc hgi1).ne_zero (monic_of_lc hgj1).ne_zero,
        ← CPolynomial.natDegree_toPoly] at hle
      have := hgji.natDegree_pos
      omega
    rw [heqi, heqj]
    refine sepOK_unramN T π rgi rgj N hN hμim hμii hμjm hμji _ ?_ ?_
    · rw [unramVal_coordsQ _ _ _ _ hdi]; exact hBi
    · rw [unramVal_coordsQ _ _ _ _ hdi]
      have : Fact (Irreducible (tp μj)) := ⟨hμji⟩
      obtain ⟨u, v, huv⟩ := hcop
      intro h0
      have := congrArg (Polynomial.aeval (ev μj Bj)) huv
      rw [map_add, map_mul, map_mul, map_one] at this
      erw [h0, hBj] at this
      rw [mul_zero, mul_zero, add_zero] at this
      exact zero_ne_one this

end Risch.AlgC.M1
