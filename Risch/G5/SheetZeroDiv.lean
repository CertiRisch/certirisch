import Risch.G5.RankLeftInv

/-!
# ADR 0038 P6, part 1: `W^N ∣ ψ₀` on sheet `0`, as divisibility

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

/-- A monic irreducible `π ∈ ℚ[x]` whose shift `π(x_A + t)` divides `tᵐ` is `x − x_A`. -/
lemma pi_of_shift_dvd (π : PQ) (hirr : Irreducible (CPolynomial.toPoly π))
    (hmon : (CPolynomial.toPoly π).Monic) (xA : ℚ) (M : ℕ)
    (h : (qpPoly p π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p])) ∣ X ^ M) :
    CPolynomial.toPoly π = X - Polynomial.C xA := by
  obtain ⟨m, -, hass⟩ := (dvd_prime_pow (prime_X (R := ℚ_[p])) _).1 h
  have hPqmon : ((qpPoly p π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))).Monic :=
    (hmon.map _).comp_X_add_C _
  have hPqX := eq_of_monic_of_associated hPqmon (monic_X_pow m) hass
  have hback : qpPoly p π = ((X : ℚ_[p][X]) ^ m).comp (X - Polynomial.C ((xA : ℚ) : ℚ_[p])) := by
    rw [← hPqX, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X]
  have hπmap : (CPolynomial.toPoly π).map (algebraMap ℚ ℚ_[p]) =
      (((X : ℚ[X]) - Polynomial.C xA) ^ m).map (algebraMap ℚ ℚ_[p]) := by
    show qpPoly p π = _
    rw [hback, X_pow_comp, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, eq_ratCast]
  have hπ := map_injective _ (FaithfulSMul.algebraMap_injective ℚ ℚ_[p]) hπmap
  rw [hπ] at hirr ⊢
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · exact absurd hirr (by rw [pow_zero]; exact not_irreducible_one)
    · rw [pow_one]
  · exfalso
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
    rw [pow_succ] at hirr
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · have := natDegree_eq_zero_of_isUnit h
      rw [natDegree_pow, natDegree_X_sub_C] at this; omega
    · have := natDegree_eq_zero_of_isUnit h
      rw [natDegree_X_sub_C] at this; omega

/-- The disc facts at one place of `E` (`fibre_place`, `disc_place_facts`). -/
lemma sheet0_facts_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : SuppFacts C B mc Bi mci s) (xA yA : ℚ) (hyA : pUnit p yA = true) (x : LPlace s)
    (hdx : inDisc p xA yA s.fins[x.1].places[x.2] = true) :
    ∃ v : HeightOneSpectrum (OC C),
      PlaceIs C s.fins[x.1].places[x.2] v.asIdeal ∧
      s.fins[x.1].places[x.2].μ.natDegree = s.fins[x.1].π.natDegree ∧
      (CPolynomial.toPoly s.fins[x.1].π).Monic ∧
      DiscPoly (((qpPoly p s.fins[x.1].π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))).map
        (algebraMap ℚ_[p] 𝕂)) := by
  have hB_basis := hsupp.fin
  have hB_span := hsupp.span
  have hfib := hsupp.fibs
  have hmax := hB_basis
  obtain ⟨v, -, -, -, huniq, -, -⟩ := fibre_place B mc hmax s.fins[x.1]
    (hfib _ (List.getElem_mem _)) ⟨x.2, x.2.2⟩
  have hv : PlaceIs C s.fins[x.1].places[x.2] v.asIdeal := (huniq v).2 rfl
  obtain ⟨h1, h2, h3⟩ := disc_place_facts_of C f hf gw hp B mc Bi mci s hsupp v s.fins[x.1]
    (List.getElem_mem _) s.fins[x.1].places[x.2] (List.getElem_mem _) hv xA yA hyA hdx
  exact ⟨v, hv, h1, h2, h3⟩

lemma sheet0_facts (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (xA yA : ℚ) (hyA : pUnit p yA = true) (x : LPlace s)
    (hdx : inDisc p xA yA s.fins[x.1].places[x.2] = true) :
    ∃ v : HeightOneSpectrum (OC C),
      PlaceIs C s.fins[x.1].places[x.2] v.asIdeal ∧
      s.fins[x.1].places[x.2].μ.natDegree = s.fins[x.1].π.natDegree ∧
      (CPolynomial.toPoly s.fins[x.1].π).Monic ∧
      DiscPoly (((qpPoly p s.fins[x.1].π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))).map
        (algebraMap ℚ_[p] 𝕂)) := by
  classical
  exact sheet0_facts_of (p := p) (hsupp := checkSupp_facts _ hsupp) (C := C) (f := f) (hf := hf) (gw := gw) (hp := hp) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (xA := xA) (yA := yA) (hyA := hyA) (x := x) (hdx := hdx)

/-- One place's factor `π(x_A + t)^{N·E(x)}` divides the sheet-`0` expansion, with integral
quotient (`div_on_sheet0`). -/
lemma sheet0_factor_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : SuppFacts C B mc Bi mci s) (E : Mults) (hE : checkMults s E = true)
    (hE0 : ∀ x : LPlace s, 0 ≤ multAt s E x) (xA yA : ℚ) (hyA : pUnit p yA = true) (x : LPlace s)
    (hdx : inDisc p xA yA s.fins[x.1].places[x.2] = true) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C s.fins[x.1].places[x.2] v.asIdeal)
    (hdeg : s.fins[x.1].places[x.2].μ.natDegree = s.fins[x.1].π.natDegree)
    (hmon : (CPolynomial.toPoly s.fins[x.1].π).Monic)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true)
    (z : FF C) (hz : InR C z b) (N : ℕ)
    (hval : ∀ v : HeightOneSpectrum (OC C),
      Place.val C (.inl v) z ≤ WithZero.exp (-((N : ℤ) * wdivFun C s E (.inl v)))) :
    ∃ q : PowerSeries ℚ_[p], IntPS q ∧
      sheetExp xA Y₀ b = shiftQp p s.fins[x.1].π xA ^ (N * (multAt s E x).toNat) * q := by
  set k : ℕ := N * (multAt s E x).toNat with hkdef
  have hwd := wdivFun_inl_of C hsupp hE x.1 x.1.2 x.2 x.2.2 v hv
  have hk : Place.val C (.inl v) z ≤ WithZero.exp (-(k : ℤ)) := by
    have h := hval v
    rw [hwd] at h
    have : ((N : ℤ) * (E.fin.getD x.1 []).getD x.2 0) = (k : ℤ) := by
      rw [hkdef]; push_cast
      rw [Int.toNat_of_nonneg (hE0 x)]; rfl
    rwa [this] at h
  obtain ⟨q, hq, heq⟩ := div_on_sheet0_of C f hf gw hp B mc Bi mci s hsupp v s.fins[x.1]
    (List.getElem_mem _) s.fins[x.1].places[x.2] (List.getElem_mem _) hv xA yA hyA
    hdx Y₀ hY hY0 b hb z hz k hk
  have hpc : PlaceCheck C B s.fins[x.1].π s.fins[x.1].places[x.2] :=
    (placeCheck_of_supp_of C B mc Bi mci s hsupp _ (List.getElem_mem _) _ (List.getElem_mem _)).2.2
  have hπpos : 0 < s.fins[x.1].π.natDegree := by
    rw [CPolynomial.natDegree_toPoly]
    exact natDegree_pos_iff_degree_pos.2
      (degree_pos_of_irreducible (irreducible_of_checkIrrQZ _ _ _ hpc.πIrr))
  have hrat : s.fins[x.1].places[x.2].μ.natDegree / s.fins[x.1].π.natDegree = 1 := by
    rw [hdeg]; exact Nat.div_self hπpos
  have hlc : (s.fins[x.1].π.coeff s.fins[x.1].π.natDegree : ℚ_[p]) = 1 := by
    rw [Monic, leadingCoeff] at hmon
    rw [CPolynomial.natDegree_toPoly, CPolynomial.coeff_toPoly, hmon]; simp
  rw [hrat, mul_one, hlc, inv_one, map_one, one_mul] at heq
  exact ⟨q, hq, heq⟩

lemma sheet0_factor (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (gw : GoodW) (hp : goodRed5 p C.n f gw = true)
    (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hsupp : checkSupp C B mc Bi mci s = true) (E : Mults) (hE : checkMults s E = true)
    (hE0 : ∀ x : LPlace s, 0 ≤ multAt s E x) (xA yA : ℚ) (hyA : pUnit p yA = true) (x : LPlace s)
    (hdx : inDisc p xA yA s.fins[x.1].places[x.2] = true) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C s.fins[x.1].places[x.2] v.asIdeal)
    (hdeg : s.fins[x.1].places[x.2].μ.natDegree = s.fins[x.1].π.natDegree)
    (hmon : (CPolynomial.toPoly s.fins[x.1].π).Monic)
    (Y₀ : PowerSeries ℚ_[p]) (hY : Y₀ ^ C.n = shiftQp p f xA)
    (hY0 : PowerSeries.constantCoeff Y₀ = (yA : ℚ_[p]))
    (b : Fin C.n → Polynomial ℚ) (hb : ∀ j i, pInt p ((b j).coeff i) = true)
    (z : FF C) (hz : InR C z b) (N : ℕ)
    (hval : ∀ v : HeightOneSpectrum (OC C),
      Place.val C (.inl v) z ≤ WithZero.exp (-((N : ℤ) * wdivFun C s E (.inl v)))) :
    ∃ q : PowerSeries ℚ_[p], IntPS q ∧
      sheetExp xA Y₀ b = shiftQp p s.fins[x.1].π xA ^ (N * (multAt s E x).toNat) * q := by
  classical
  exact sheet0_factor_of (p := p) (hsupp := checkSupp_facts _ hsupp) (C := C) (f := f) (hf := hf) (gw := gw) (hp := hp) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (E := E) (hE := hE) (hE0 := hE0) (xA := xA) (yA := yA) (hyA := hyA) (x := x) (hdx := hdx) (v := v) (hv := hv) (hdeg := hdeg) (hmon := hmon) (Y₀ := Y₀) (hY := hY) (hY0 := hY0) (b := b) (hb := hb) (z := z) (hz := hz) (N := N) (hval := hval)

/-- **Sheet `0`, divisibility form.** -/
theorem sheet0_div_of (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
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
      Place.val C (.inl v) z ≤ WithZero.exp (-((N : ℤ) * wdivFun C s E (.inl v))))
    (hS : IntPS (sheetExp xA Y₀ b)) :
    ∃ W : ℤ_[p][X], W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      (W.natDegree : ℤ) = degE s E ∧
      ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) ∣ liftZ (sheetExp xA Y₀ b) hS ∧
      (W = X ^ W.natDegree → ∀ x : LPlace s, multAt s E x ≠ 0 →
        CPolynomial.toPoly s.fins[x.1].π = X - Polynomial.C xA) := by
  classical
  obtain ⟨hx, hY₀, -⟩ := intPS_sheetExp C f hf gw hp xA yA hyA Y₀ hY hY0 b hb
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
    exact sheet0_facts_of C f hf gw hp B mc Bi mci s hsupp xA yA hyA x (hdiscE x (hI x hx))
  choose vx hvx hdegx hmonx hdiscx using hfacts
  -- the factors
  let Pq : LPlace s → ℚ_[p][X] := fun x =>
    (qpPoly p s.fins[x.1].π).comp (X + Polynomial.C ((xA : ℚ) : ℚ_[p]))
  let WP : LPlace s → ℤ_[p][X] := fun x =>
    if h : x ∈ I then liftZP (Pq x) (int_of_disc _ (hdiscx x h)) ^ (multAt s E x).toNat else 1
  let D : LPlace s → ℤ_[p][X] := fun x => WP x ^ N
  have hpc : ∀ x : LPlace s, PlaceCheck C B s.fins[x.1].π s.fins[x.1].places[x.2] := fun x =>
    (placeCheck_of_supp_of C B mc Bi mci s hsupp _ (List.getElem_mem _) _ (List.getElem_mem _)).2.2
  have hWPd : ∀ x ∈ I, (WP x).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := fun x h => by
    simp only [WP, h, ↓reduceDIte]
    exact isDistinguishedAt_pow (isDistinguishedAt_liftZP _ (hdiscx x h)) _
  have hDd : ∀ x ∈ I, (D x).IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := fun x h =>
    isDistinguishedAt_pow (hWPd x h) N
  have hWPmap : ∀ x (h : x ∈ I), (WP x).map ι = Pq x ^ (multAt s E x).toNat := fun x h => by
    simp only [WP, h, ↓reduceDIte, Polynomial.map_pow, map_liftZP]
  have hDmap : ∀ x (h : x ∈ I), (D x).map ι = Pq x ^ (N * (multAt s E x).toNat) := fun x h => by
    simp only [D, Polynomial.map_pow, hWPmap x h, ← pow_mul, mul_comm]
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
    obtain ⟨q, hq, heq⟩ := sheet0_factor_of C f hf gw hp B mc Bi mci s hsupp E hE hE0 xA yA hyA x
      (hdiscE x (hI x hx)) (vx x hx) (hvx x hx) (hdegx x hx) (hmonx x hx) Y₀ hY hY0 b hb z hz N hval
    refine ⟨liftZ q hq, map_ι_injective ?_⟩
    rw [map_liftZ, map_mul, map_liftZ, ← Polynomial.polynomial_map_coe, hDmap x hx, heq,
      Polynomial.coe_pow]
    rfl
  -- combine
  obtain ⟨g, hg⟩ := dvd_prod_of_dvd_dist I D hDd hcop hdiv
  have hinj : Function.Injective ι := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨W, hWdef⟩ : ∃ W, W = ∏ x ∈ I, WP x := ⟨_, rfl⟩
  have hWd : W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) := hWdef ▸ dist_prod I WP hWPd
  have hprod : ∏ x ∈ I, D x = W ^ N := by rw [hWdef, ← Finset.prod_pow]
  -- the degree of `W`
  have hdegWP : ∀ x ∈ I, (WP x).natDegree =
      (multAt s E x).toNat * s.fins[x.1].places[x.2].μ.natDegree := by
    intro x hx
    rw [← natDegree_map_eq_of_injective hinj, hWPmap x hx, natDegree_pow, hdegx x hx]
    congr 1
    simp only [Pq, qpPoly]
    rw [natDegree_comp, natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℚ ℚ_[p]),
      natDegree_X_add_C, mul_one, CPolynomial.natDegree_toPoly]
  have hdegW : (W.natDegree : ℤ) = degE s E := by
    rw [hWdef, natDegree_prod_of_monic _ _ fun x hx => (hWPd x hx).monic, degE_eq_sum s E hE,
      Nat.cast_sum, hIdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with h
    · rw [hdegWP x (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)]
      push_cast
      rw [Int.toNat_of_nonneg (hE0 x)]
    · rw [not_not.1 h]; ring
  refine ⟨W, hWd, hdegW, ⟨g, by rw [← hprod]; exact hg⟩, fun hWX x hx0 => ?_⟩
  -- `W = Xᵐ`: every factor `π_w(x_A + t)` is a power of `t`, so `π_w = x − x_A`
  have hx : x ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩
  have hk1 : 1 ≤ (multAt s E x).toNat := by
    have := hE0 x; omega
  have hdvdW : liftZP (Pq x) (int_of_disc _ (hdiscx x hx)) ∣ W := by
    rw [hWdef]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem WP hx)
    simp only [WP, hx, ↓reduceDIte]
    exact dvd_pow_self _ (by omega)
  have hdvdX : Pq x ∣ X ^ W.natDegree := by
    have := Polynomial.map_dvd ι hdvdW
    rwa [map_liftZP, hWX, Polynomial.map_pow, map_X] at this
  exact pi_of_shift_dvd (p := p) _ (irreducible_of_checkIrrQZ _ _ _ (hpc x).πIrr) (hmonx x hx) xA _
    hdvdX

theorem sheet0_div (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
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
      Place.val C (.inl v) z ≤ WithZero.exp (-((N : ℤ) * wdivFun C s E (.inl v))))
    (hS : IntPS (sheetExp xA Y₀ b)) :
    ∃ W : ℤ_[p][X], W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧
      (W.natDegree : ℤ) = degE s E ∧
      ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) ∣ liftZ (sheetExp xA Y₀ b) hS ∧
      (W = X ^ W.natDegree → ∀ x : LPlace s, multAt s E x ≠ 0 →
        CPolynomial.toPoly s.fins[x.1].π = X - Polynomial.C xA) := by
  classical
  exact sheet0_div_of (p := p) (hsupp := checkSupp_facts _ hsupp) (C := C) (f := f) (hf := hf) (gw := gw) (hp := hp) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (E := E) (hE := hE) (hE0 := hE0) (xA := xA) (yA := yA) (hyA := hyA) (hdiscE := hdiscE) (Y₀ := Y₀) (hY := hY) (hY0 := hY0) (b := b) (hb := hb) (z := z) (hz := hz) (N := N) (hval := hval) (hS := hS)

end Risch.G5
