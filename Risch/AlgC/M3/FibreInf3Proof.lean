import Risch.AlgC.M3.FibreInf3Place

/-!
# ADR 0060 stage S2: M3-S10, the fibre at infinity on K1 passes `checkFibre`

`checkFibre` is the general place check (G2-E7: every place witness, `Σ eᵢ·deg μᵢ = n`, separators);
`fibreInfOf3` (M3-D12) is a cyclic-specific producer judged by it. The places: the monic irreducible
factors `q` of `Yᵍ − ℓ` over ℚ (squarefree: `ℓ ≠ 0`, characteristic 0), each passing
`checkPlace_infW3` with `βᵍ = ℓ` (`q(β) = 0`); `Σ e·deg q = e·g = n`; the separators `qᵢ(u)` read
by `infW3_sep_reading` (`qᵢ(βᵢ) = 0`, `qᵢ(βⱼ) ≠ 0` by coprimality). The bookkeeping is milestone 1's
`checkFibre_fibreQ`'s.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Polynomial

local notation "tp" => CPolynomial.toPoly

/-- **The place of a factor `q` of `Yᵍ − ℓ`** (as `infWq3` builds it): a residue field `ℚ[z]/(μ)` with
`deg μ = deg q` and `q(β) = 0` (so `βᵍ = ℓ`), and the residue generator's case. -/
lemma infWq3_spec {C : Curve} (N : ℕ) (q : PQ) (hq : q.leadingCoeff = 1) (hqirr : Irreducible (tp q))
    (hqK : tp q ∣ X ^ (infData3 C).g - Polynomial.C (infData3 C).ℓ) (hnC : (infData3 C).n = C.n)
    (hg1 : 0 < (infData3 C).g) :
    ∃ μ B : PQ, ∃ rg : List PQ, infWq3 (infData3 C) N q = infW3 (infData3 C) N μ B rg ∧ μ.leadingCoeff = 1 ∧
      Irreducible (tp μ) ∧ μ.natDegree = q.natDegree ∧ Polynomial.aeval (ev μ B) (tp q) = 0 ∧
      ((μ = pX ∧ rg = []) ∨ (ev μ B = ev μ pX ∧ rg = uvec C.n (infData3 C).e 1 ∧ 2 ≤ (infData3 C).g)) := by
  have hXirr : Irreducible (tp pX) := by
    rw [show tp pX = X from CPolynomial.X_toPoly]; exact Polynomial.irreducible_X
  by_cases h1 : q.natDegree ≤ 1
  · obtain ⟨hlin, hd1⟩ := toPoly_lin hq hqirr h1
    refine ⟨pX, pC (-q.coeff 0), [], by rw [infWq3, if_pos h1], pX_lc, hXirr, by rw [pX_natDegree, hd1], ?_,
      Or.inl ⟨rfl, rfl⟩⟩
    rw [hlin, ev_pC, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_self]
  · refine ⟨q, pX, uvec (infData3 C).n (infData3 C).e 1, by rw [infWq3, if_neg h1], hq, hqirr, rfl,
      (aeval_ev_pX q).trans (ev_self q), Or.inr ⟨rfl, by rw [hnC], ?_⟩⟩
    have hle := Polynomial.natDegree_le_of_dvd hqK (Polynomial.X_pow_sub_C_ne_zero hg1 _)
    rw [Polynomial.natDegree_X_pow_sub_C, ← CPolynomial.natDegree_toPoly] at hle
    omega

/-- **The separator condition at infinity** for `q(u)` between the places of `βᵢ` (`q(βᵢ) = 0`) and `βⱼ`
(`q(βⱼ) ≠ 0`). -/
lemma sepOK_infW3 {C : Curve} (h : kumSqf C = true) (N : ℕ) (hNge : infN3 (infData3 C) ≤ N) (μi Bi μj Bj : PQ) (rgi rgj : List PQ)
    (hμi : μi.leadingCoeff = 1) (hμj : μj.leadingCoeff = 1) [Fact (Irreducible (tp μi))] [Fact (Irreducible (tp μj))]
    (hβi : ev μi Bi ^ (infData3 C).g = algebraMap ℚ (Kμ μi) (infData3 C).ℓ)
    (hβj : ev μj Bj ^ (infData3 C).g = algebraMap ℚ (Kμ μj) (infData3 C).ℓ)
    (q : PQ) (hq : q.natDegree < (infData3 C).g)
    (hzi : Polynomial.aeval (ev μi Bi) (tp q) = 0) (hnzj : Polynomial.aeval (ev μj Bj) (tp q) ≠ 0) :
    sepOK C.atInf (biInf C) (infW3 (infData3 C) N μi Bi rgi) (infW3 (infData3 C) N μj Bj rgj) (coordsInf3 (infData3 C) q) = true := by
  obtain ⟨hdi, hli, hzi', -⟩ := infW3_sep_reading h N hNge μi Bi rgi hμi hβi q hq
  obtain ⟨hdj, hlj, -, hnzj'⟩ := infW3_sep_reading h N hNge μj Bj rgj hμj hβj q hq
  have h1 := hzi' hzi
  have h2 := hnzj' hnzj
  simp only [sepOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact (congrArg (· + 1 < _) hdi).mpr hli
  · exact lt_of_lt_of_le (lt_of_eq_of_lt hdi (Nat.lt_succ_self _)) h1
  · exact (congrArg (· < _) hdj).mpr (lt_trans (Nat.lt_succ_self _) hlj)
  · exact h2.trans hdj.symm

/-- **M3-S10 generalized (§11ac item 1).** The fibre at infinity at any precision `P` passes `checkFibre` against
`biInf`. -/
theorem checkFibre_fibreInfAt3 (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true) (P : ℕ) :
    checkFibre C.atInf (biInf C) (fibreInfAt3 C P) = true := by
  classical
  set N := max (infN3 (infData3 C)) P with hNdef
  have hNge : infN3 (infData3 C) ≤ N := le_max_left _ _
  obtain ⟨hn2, hDn, he1, heg, -, -, -, -, -, hℓ, -⟩ := inf3_ctx h
  set D := infData3 C with hD
  have hg1 : 0 < D.g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at heg; omega)
  have hKt := toPoly_kummerQ D.g D.ℓ
  set K := pX ^ D.g - pC D.ℓ with hK
  have hKm : (tp K).Monic := by rw [hKt]; exact Polynomial.monic_X_pow_sub_C D.ℓ (by omega)
  have hK0 : K ≠ 0 := fun h0 => by rw [h0, CPolynomial.toPoly_zero] at hKm; exact hKm.ne_zero rfl
  obtain ⟨hexp, hnd, hmem⟩ := factorQ_spec K hK0
  rw [CPolynomial.leadingCoeff_toPoly, hKm.leadingCoeff] at hexp
  set L := factorQ K with hL
  have hprod : tp K = (L.map fun qe => tp qe.1 ^ qe.2).prod := by
    conv_lhs => rw [← hexp]
    rw [expandF, CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.C_1, one_mul, Risch.Poly.toPoly_list_prod,
      List.map_map]
    exact congrArg List.prod (List.map_congr_left fun qe _ => CPolynomial.toPoly_pow _ _)
  have hsq : Squarefree (tp K) := by
    rw [hKt]; exact (Polynomial.separable_X_pow_sub_C D.ℓ (by norm_cast; omega) hℓ).squarefree
  have hdvdK : ∀ qe ∈ L, tp qe.1 ^ qe.2 ∣ tp K := fun qe hqe => by
    rw [hprod]; exact List.dvd_prod (List.mem_map_of_mem hqe)
  have he1' : ∀ qe ∈ L, qe.2 = 1 := by
    intro qe hqe
    obtain ⟨-, hirr, he⟩ := hmem qe hqe
    by_contra hne
    have h2 : tp qe.1 * tp qe.1 ∣ tp K :=
      (by rw [← sq]; exact pow_dvd_pow _ (by omega) : tp qe.1 * tp qe.1 ∣ tp qe.1 ^ qe.2).trans (hdvdK qe hqe)
    exact hirr.not_isUnit (hsq _ h2)
  have hgK : ∀ qe ∈ L, tp qe.1 ∣ X ^ D.g - Polynomial.C D.ℓ := fun qe hqe => by
    rw [← hKt]; exact (dvd_pow_self _ (by have := (hmem qe hqe).2.2; omega)).trans (hdvdK qe hqe)
  have hdeg : (L.map fun qe => qe.1.natDegree).sum = D.g := by
    have h := congrArg Polynomial.natDegree hprod
    rw [hKt, Polynomial.natDegree_X_pow_sub_C, ← Multiset.prod_coe,
      Polynomial.natDegree_multiset_prod_of_monic _ (fun f hf => ?_), Multiset.map_coe, Multiset.sum_coe, List.map_map] at h
    · rw [h]
      exact congrArg List.sum (List.map_congr_left fun qe hqe => by
        simp only [Function.comp, (monic_of_lc (hmem qe hqe).1).natDegree_pow, he1' qe hqe, one_mul,
          CPolynomial.natDegree_toPoly])
    · obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hf)
      exact (monic_of_lc (hmem qe hqe).1).pow _
  set gs := L.map (·.1) with hgs
  have hgs_def : infFactors3 D = gs := rfl
  have hgs_mem : ∀ q ∈ gs, q.leadingCoeff = 1 ∧ Irreducible (tp q) ∧ tp q ∣ X ^ D.g - Polynomial.C D.ℓ := by
    intro q hq
    obtain ⟨qe, hqe, rfl⟩ := List.mem_map.1 hq
    exact ⟨(hmem qe hqe).1, (hmem qe hqe).2.1, hgK qe hqe⟩
  have hspec := fun q (hq : q ∈ gs) =>
    infWq3_spec (C := C) N q (hgs_mem q hq).1 (hgs_mem q hq).2.1 (hgs_mem q hq).2.2 hDn hg1
  -- `βᵍ = ℓ` from `q(β) = 0`
  have hβ : ∀ q ∈ gs, ∀ μ B : PQ, Polynomial.aeval (ev μ B) (tp q) = 0 →
      ev μ B ^ D.g = algebraMap ℚ (Kμ μ) D.ℓ := by
    intro q hq μ B h0
    obtain ⟨k, hk⟩ := (hgs_mem q hq).2.2
    have := congrArg (Polynomial.aeval (ev μ B)) hk
    rw [map_mul, h0, zero_mul, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at this
    exact sub_eq_zero.1 this
  have hpX1 : pX.natDegree = 1 := pX_natDegree
  show checkFibre C.atInf (biInf C) ⟨pX, gs.map (infWq3 D N), sepsOf (gs.map (coordsInf3 D))⟩ = true
  have hdegs : (gs.map fun q => q.natDegree).sum = D.g := by rw [hgs, List.map_map]; exact hdeg
  clear_value gs
  refine checkFibre_of_parts C.atInf (biInf C) pX (gs.map (infWq3 D N)) (gs.map (coordsInf3 D)) (by simp) ?_ ?_ ?_
  · intro w hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
    obtain ⟨μ, B, rg, heq, hμlc, hμirr, -, h0, hrg⟩ := hspec q hq
    have : Fact (Irreducible (tp μ)) := ⟨hμirr⟩
    rw [heq, hpX1, Nat.mod_one]
    exact ⟨checkPlace_infW3 h N hNge μ B rg hμlc (hβ q hq μ B h0) hrg, rfl⟩
  · rw [List.map_map, show C.atInf.n = D.e * D.g by rw [heg, hDn]; rfl, ← hdegs, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun q hq => by
      obtain ⟨μ, B, rg, heq, -, -, hμd, -⟩ := hspec q hq
      show (infWq3 (infData3 C) N q).e * ((infWq3 (infData3 C) N q).μ.natDegree / pX.natDegree) = (infData3 C).e * q.natDegree
      rw [heq, hpX1, Nat.div_one]
      exact congrArg _ hμd)
  · intro i j hij hj
    simp only [List.length_map] at hj
    have hi : i < gs.length := by omega
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hj),
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_map, List.getElem_map]
    obtain ⟨hgi1, hgii, hgiK⟩ := hgs_mem _ (List.getElem_mem hi)
    obtain ⟨hgj1, hgji, hgjK⟩ := hgs_mem _ (List.getElem_mem hj)
    obtain ⟨μi, Bi, rgi, heqi, hμilc, hμii, -, hBi, -⟩ := hspec _ (List.getElem_mem hi)
    obtain ⟨μj, Bj, rgj, heqj, hμjlc, hμji, -, hBj, -⟩ := hspec _ (List.getElem_mem hj)
    have hcop : IsCoprime (tp gs[i]) (tp gs[j]) := by
      refine (hgii.coprime_iff_not_dvd).2 fun hd => ?_
      have := Polynomial.eq_of_monic_of_associated (monic_of_lc hgi1) (monic_of_lc hgj1) (hgii.associated_of_dvd hgji hd)
      have := (hnd.getElem_inj_iff).1 (CPolynomial.toPoly_injective this)
      omega
    have hdi : gs[i].natDegree < D.g := by
      have hle := Polynomial.natDegree_le_of_dvd (hcop.mul_dvd hgiK hgjK) (Polynomial.X_pow_sub_C_ne_zero hg1 D.ℓ)
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_mul (monic_of_lc hgi1).ne_zero (monic_of_lc hgj1).ne_zero,
        ← CPolynomial.natDegree_toPoly] at hle
      have := hgji.natDegree_pos
      omega
    have hnz : Polynomial.aeval (ev μj Bj) (tp gs[i]) ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hcop
      intro h0
      have := congrArg (Polynomial.aeval (ev μj Bj)) huv
      rw [map_add, map_mul, map_mul, map_one, h0, hBj, mul_zero, mul_zero, add_zero] at this
      have hF : Fact (Irreducible (tp μj)) := ⟨hμji⟩
      exact zero_ne_one this
    have hβi := hβ _ (List.getElem_mem hi) μi Bi hBi
    have hβj := hβ _ (List.getElem_mem hj) μj Bj hBj
    have : Fact (Irreducible (tp μi)) := ⟨hμii⟩
    have : Fact (Irreducible (tp μj)) := ⟨hμji⟩
    show sepOK C.atInf (biInf C) (infWq3 (infData3 C) N gs[i]) (infWq3 (infData3 C) N gs[j])
      (coordsInf3 (infData3 C) gs[i]) = true
    rw [heqi, heqj]
    exact sepOK_infW3 h N hNge μi Bi μj Bj rgi rgj hμilc hμjlc hβi hβj gs[i] hdi hBi hnz

/-- **M3-S10 (M1-S6 on K1).** The fibre at infinity passes `checkFibre` against `biInf`. -/
theorem checkFibre_fibreInfOf3 (C : Curve) [Fact (Irreducible C.toPolyK)] (h : kumSqf C = true) :
    checkFibre C.atInf (biInf C) (fibreInfOf3 C) = true := by
  rw [fibreInfOf3_eq_At]; exact checkFibre_fibreInfAt3 C h 0

end Risch.AlgC.M3
