import Risch.G5.SheetZero

/-!
# ADR 0038 P4, part 13b: `W^N ∣ ψ₀` on sheet `0`

`sheet0_vanish`: if `ord_v z ≥ N·E(v)` at every finite place and every place of `E` lies in `A`'s
disc, the sheet-`0` expansion of `z` (integral coordinates) is divisible over `ℤ_p` by the
distinguished `W = ∏_{E(w) ≠ 0} π_w(x_A + s)^{N·E(w)}` of degree `N·deg E` (P3c at each place;
the factors are pairwise coprime: distinct fibres have distinct `π`, and a fibre has one disc place,
`disc_place_unique`). So its first `N·deg E` coefficients lie in `p·ℤ_p`.
-/

namespace Risch.G5

open Risch.GC Risch.GCInt Polynomial IsDedekindDomain CompPoly

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ι" => (algebraMap ℤ_[p] ℚ_[p])

set_option maxHeartbeats 400000 in
/-- **Sheet `0`.** -/
theorem sheet0_vanish_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : SuppFacts C B mc Bi mci s) (E : Mults) (hE : checkMults s E = true)
    (hE0 : ∀ x : LPlace s, 0 ≤ multAt s E x) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hdiscE : ∀ x : LPlace s, multAt s E x ≠ 0 → inDisc p xA yA s.fins[x.1].places[x.2] = true)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true)
    (z : FF C) (hz : InR C z b) (N : ℕ)
    (hval : ∀ v : HeightOneSpectrum (OC C),
      Place.val C (.inl v) z ≤ WithZero.exp (-((N : ℤ) * wdivFun C s E (.inl v)))) :
    ∀ i : ℕ, (i : ℤ) < N * degE s E → ‖PowerSeries.coeff i (sheetExp xA Y₀ b)‖ < 1 := by
  classical
  obtain ⟨hx, hY₀, hS⟩ := intPS_sheetExp C f hf gw hp xA yA hyA Y₀ hY hY0 b hb
  have hB_basis := hsupp.fin
  have hB_span := hsupp.span
  have hfib := hsupp.fibs
  have hdist := hsupp.dist
  have hmax := hB_basis
  set I : Finset (LPlace s) := Finset.univ.filter fun x => multAt s E x ≠ 0 with hIdef
  have hI : ∀ x ∈ I, multAt s E x ≠ 0 := fun x hx => (Finset.mem_filter.1 hx).2
  -- the disc facts at each place of `E`
  have hfacts : ∀ x ∈ I, ∃ v : HeightOneSpectrum (OC C),
      PlaceIs C s.fins[x.1].places[x.2] v.asIdeal ∧
      s.fins[x.1].places[x.2].μ.natDegree = s.fins[x.1].π.natDegree ∧
      (CPolynomial.toPoly s.fins[x.1].π).Monic ∧
      DiscPoly (((qpPoly p s.fins[x.1].π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))).map
        (algebraMap ℚ_[p] 𝕂)) := by
    intro x hx
    obtain ⟨v, -, -, -, huniq, -, -⟩ := fibre_place B mc hmax s.fins[x.1]
      (hfib _ (List.getElem_mem _)) ⟨x.2, x.2.2⟩
    have hv : PlaceIs C s.fins[x.1].places[x.2] v.asIdeal := (huniq v).2 rfl
    obtain ⟨h1, h2, h3⟩ := disc_place_facts_of C f hf gw hp B mc Bi mci s hsupp v s.fins[x.1]
      (List.getElem_mem _) s.fins[x.1].places[x.2] (List.getElem_mem _) hv xA yA hyA
      (hdiscE x (Finset.mem_filter.1 hx).2)
    exact ⟨v, hv, h1, h2, h3⟩
  choose vx hvx hdegx hmonx hdiscx using hfacts
  -- the factors
  let Pq : LPlace s → ℚ_[p][X] := fun x =>
    (qpPoly p s.fins[x.1].π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))
  let D : LPlace s → ℤ_[p][X] := fun x =>
    if h : x ∈ I then liftZP (Pq x) (int_of_disc _ (hdiscx x h)) ^ (N * (multAt s E x).toNat) else 1
  have hpc : ∀ x : LPlace s, PlaceCheck C B s.fins[x.1].π s.fins[x.1].places[x.2] := fun x =>
    (placeCheck_of_supp_of C B mc Bi mci s hsupp _ (List.getElem_mem _) _ (List.getElem_mem _)).2.2
  have hDd : ∀ x ∈ I, (D x).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := fun x h => by
    simp only [D, h, ↓reduceDIte]
    exact isDistinguishedAt_pow (isDistinguishedAt_liftZP _ (hdiscx x h)) _
  have hDmap : ∀ x (h : x ∈ I), (D x).map ι = Pq x ^ (N * (multAt s E x).toNat) := fun x h => by
    simp only [D, h, ↓reduceDIte, Polynomial.map_pow, map_liftZP]
  -- coprimality
  have hcop : (I : Set (LPlace s)).Pairwise fun x y => IsCoprime ((D x).map ι) ((D y).map ι) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    rw [hDmap x hx, hDmap y hy]
    refine IsCoprime.pow ?_
    obtain ⟨k, i⟩ := x
    obtain ⟨k', j⟩ := y
    by_cases hkk : k = k'
    · subst hkk
      exfalso
      have hi : inDisc p xA yA (s.fins[k].places.get i) = true := by
        rw [List.get_eq_getElem]; exact hdiscE ⟨k, i⟩ (hI _ hx)
      have hj : inDisc p xA yA (s.fins[k].places.get j) = true := by
        rw [List.get_eq_getElem]; exact hdiscE ⟨k, j⟩ (hI _ hy)
      have hij : i = j := disc_place_unique_of C f hf gw hp B mc hB_basis s.fins[k] (hfib _ (List.getElem_mem _))
        xA yA hyA i j hi hj
      exact hxy (by rw [hij])
    · have hne : s.fins[k].π ≠ s.fins[k'].π := by
        have := hdist k k' k.2 k'.2 (fun h => hkk (Fin.ext h))
        simpa [List.getElem?_eq_getElem k.2, List.getElem?_eq_getElem k'.2] using this
      exact shift_coprime _ _ (irreducible_of_checkIrrQZ _ _ _ (hpc ⟨k, i⟩).πIrr)
        (irreducible_of_checkIrrQZ _ _ _ (hpc ⟨k', j⟩).πIrr) (hmonx _ hx) (hmonx _ hy) hne xA
  -- each factor divides the lifted expansion
  have hdiv : ∀ x ∈ I, (D x : PowerSeries ℤ_[p]) ∣ liftZ _ hS := by
    intro x hx
    set k : ℕ := N * (multAt s E x).toNat with hkdef
    have hwd := wdivFun_inl_of C hsupp hE x.1 x.1.2 x.2 x.2.2 (vx x hx) (hvx x hx)
    have hk : Place.val C (.inl (vx x hx)) z ≤ WithZero.exp (-(k : ℤ)) := by
      have h := hval (vx x hx)
      rw [hwd] at h
      have : ((N : ℤ) * (E.fin.getD x.1 []).getD x.2 0) = (k : ℤ) := by
        rw [hkdef]; push_cast
        rw [Int.toNat_of_nonneg (hE0 x)]; rfl
      rwa [this] at h
    obtain ⟨q, hq, heq⟩ := div_on_sheet0_of C f hf gw hp B mc Bi mci s hsupp (vx x hx) s.fins[x.1]
      (List.getElem_mem _) s.fins[x.1].places[x.2] (List.getElem_mem _) (hvx x hx) xA yA hyA
      (hdiscE x (hI x hx)) Y₀ hY hY0 b hb z hz k hk
    have hπpos : 0 < s.fins[x.1].π.natDegree := by
      rw [CPolynomial.natDegree_toPoly]
      exact natDegree_pos_iff_degree_pos.2
        (degree_pos_of_irreducible (irreducible_of_checkIrrQZ _ _ _ (hpc x).πIrr))
    have hrat : s.fins[x.1].places[x.2].μ.natDegree / s.fins[x.1].π.natDegree = 1 := by
      rw [hdegx x hx]; exact Nat.div_self hπpos
    have hlc : (s.fins[x.1].π.coeff s.fins[x.1].π.natDegree : ℚ_[p]) = 1 := by
      have := hmonx x hx
      rw [Monic, leadingCoeff] at this
      rw [CPolynomial.natDegree_toPoly, CPolynomial.coeff_toPoly, this]; simp
    rw [hrat, mul_one, hlc, inv_one, map_one, one_mul] at heq
    refine ⟨liftZ q hq, map_ι_injective ?_⟩
    rw [map_liftZ, map_mul, map_liftZ, ← Polynomial.polynomial_map_coe, hDmap x hx, heq,
      Polynomial.coe_pow]
    rfl
  -- combine
  obtain ⟨g, hg⟩ := dvd_prod_of_dvd_dist I D hDd hcop hdiv
  have hWd := dist_prod I D hDd
  -- the degree of `W`
  have hdegD : ∀ x ∈ I, (D x).natDegree =
      N * (multAt s E x).toNat * s.fins[x.1].places[x.2].μ.natDegree := by
    intro x hx
    have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
    rw [← natDegree_map_eq_of_injective hinj, hDmap x hx, natDegree_pow, hdegx x hx]
    congr 1
    simp only [Pq, qpPoly]
    rw [natDegree_comp, natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℚ ℚ_[p]),
      natDegree_X_add_C, mul_one, CPolynomial.natDegree_toPoly]
  have hdegW : ((∏ x ∈ I, D x).natDegree : ℤ) = N * degE s E := by
    rw [natDegree_prod_of_monic _ _ fun x hx => (hDd x hx).monic, degE_eq_sum s E hE,
      Finset.mul_sum, Nat.cast_sum, hIdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [hdegD x (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)]
      push_cast
      rw [Int.toNat_of_nonneg (hE0 x)]; ring
    · rw [not_not.1 h]; ring
  intro i hi
  have hiW : i < (∏ x ∈ I, D x).natDegree := by omega
  have hc : PowerSeries.coeff i (liftZ _ hS) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [hg, PowerSeries.coeff_mul]
    refine Ideal.sum_mem _ fun ab hab => ?_
    have hab' : ab.1 + ab.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    refine Ideal.mul_mem_right _ _ ?_
    rw [Polynomial.coeff_coe]
    exact hWd.mem (by omega)
  have hcoe : PowerSeries.coeff i (sheetExp xA Y₀ b) = ι (PowerSeries.coeff i (liftZ _ hS)) := by
    conv_lhs => rw [← map_liftZ _ hS]
    rw [PowerSeries.coeff_map]
  rw [hcoe]
  change ‖((PowerSeries.coeff i (liftZ _ hS) : ℤ_[p]) : ℚ_[p])‖ < 1
  rw [PadicInt.norm_coe]
  rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hc

theorem sheet0_vanish (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (E : Mults) (hE : checkMults s E = true)
    (hE0 : ∀ x : LPlace s, 0 ≤ multAt s E x) (xA yA : ℚ) (hyA : pUnit p yA = true)
    (hdiscE : ∀ x : LPlace s, multAt s E x ≠ 0 → inDisc p xA yA s.fins[x.1].places[x.2] = true)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true)
    (z : FF C) (hz : InR C z b) (N : ℕ)
    (hval : ∀ v : HeightOneSpectrum (OC C),
      Place.val C (.inl v) z ≤ WithZero.exp (-((N : ℤ) * wdivFun C s E (.inl v)))) :
    ∀ i : ℕ, (i : ℤ) < N * degE s E → ‖PowerSeries.coeff i (sheetExp xA Y₀ b)‖ < 1 := by
  classical
  exact sheet0_vanish_of (p := p) (hsupp := checkSupp_facts _ hsupp) (C := C) (f := f) (hf := hf) (gw := gw) (hp := hp) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (E := E) (hE := hE) (hE0 := hE0) (xA := xA) (yA := yA) (hyA := hyA) (hdiscE := hdiscE) (Y₀ := Y₀) (hY := hY) (hY0 := hY0) (b := b) (hb := hb) (z := z) (hz := hz) (N := N) (hval := hval)

end Risch.G5
