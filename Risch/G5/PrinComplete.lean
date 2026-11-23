import Risch.G5.RepExt

/-!
# ADR 0038 amendment C, C4-S1 and C4-S2: `checkPrin` complete at sufficient precision

* the canonical certificate: `δ = Π π^K` clears `a`'s poles (they lie over listed fibres, and a
  listed `π` has valuation `≤ exp(−1)` at its places), coordinates of `δ·a` and `δ·a⁻¹` in the
  checked basis (`span_eq_integralClosure`), unique (`bv_indepA`);
* the readings: `ordFin`/`ordInf` return *some* order once the witness is longer than a bound that
  depends on the places only (C0-S1: every re-witnessing names the same places); the soundness
  lemmas (`ord_of_ordFin`, `ord_inf_exact`) then pin it to `D − E`.
-/

namespace Risch.G5

open Risch.GC CompPoly IsDedekindDomain

section Coords

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- `exists_coords` on support facts (route (b)): the span equation is `SuppFacts.span`. -/
lemma exists_coords_of (hmax : BasisFacts C B mc)
    (hspan : B.span C = (integralClosure (Polynomial ℚ) (FF C)).toSubmodule)
    (z : FF C) (hz : z ∈ integralClosure (Polynomial ℚ) (FF C)) :
    ∃ u : List PQ, u.length = C.n ∧ vecL B C u = z := by
  have hz' : z ∈ B.span C := by rw [hspan]; exact hz
  rw [OrderBasis.span, Submodule.mem_span_range_iff_exists_fun] at hz'
  obtain ⟨β, hβ⟩ := hz'
  refine ⟨(List.range C.n).map fun i => if h : i < C.n then
      CPolynomial.ringEquiv.symm (β ⟨i, h⟩) else 0, by simp, ?_⟩
  rw [← hβ, ← bv_eq_elem hmax, vecL]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have e : ∀ p : Polynomial ℚ, CPolynomial.toPoly (CPolynomial.ringEquiv.symm p) = p := fun p => by
    have := CPolynomial.ringEquiv_apply (R := ℚ) (CPolynomial.ringEquiv.symm p)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  simp [lget, List.getD_eq_getElem?_getD, i.2, e]

/-- Every integral element has coordinates (a list of length `n`) in the checked basis. -/
lemma exists_coords (hB : checkMax C B mc = true) (z : FF C) (hz : z ∈ integralClosure (Polynomial ℚ) (FF C)) :
    ∃ u : List PQ, u.length = C.n ∧ vecL B C u = z :=
  exists_coords_of (checkMaxAt_basis (checkMaxAt_of_checkMax hB)) (span_eq_integralClosure C B mc hB) z hz

/-- Coordinates are unique below `n`. -/
lemma lget_eq_of_vecL_eq (hmax : BasisFacts C B mc) {u v : List PQ}
    (h : vecL B C u = vecL B C v) : ∀ i < C.n, lget u i = lget v i := by
  have hli := bv_indepA hmax
  rw [Fintype.linearIndependent_iff] at hli
  have h0 := hli (fun i => CPolynomial.toPoly (lget u i) - CPolynomial.toPoly (lget v i)) (by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [show (∑ i : Fin C.n, CPolynomial.toPoly (lget u i) • bv B C i) = vecL B C u from rfl,
      show (∑ i : Fin C.n, CPolynomial.toPoly (lget v i) • bv B C i) = vecL B C v from rfl, h, sub_self])
  intro i hi
  apply CPolynomial.toPoly_injective
  exact sub_eq_zero.1 (h0 ⟨i, hi⟩)

end Coords

section Clear

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma val_poly_le_one (v : HeightOneSpectrum (OC C)) (p : Polynomial ℚ) :
    v.valuation (FF C) (ιA p) ≤ 1 := by
  rw [show ιA p = algebraMap (OC C) (FF C) (algebraMap (Polynomial ℚ) (OC C) p) from rfl,
    HeightOneSpectrum.valuation_of_algebraMap]
  exact v.intValuation_le_one _

/-- `Π π^K` has valuation `≤ exp(−K)` at a place over one of its fibres. -/
lemma val_piPow_le (fins : List FibreW) (K k : ℕ) (hk : k < fins.length) (v : HeightOneSpectrum (OC C))
    (hmem : algebraMap (Polynomial ℚ) (OC C) (CPolynomial.toPoly fins[k].π) ∈ v.asIdeal) :
    v.valuation (FF C) (ιA (CPolynomial.toPoly (piPow (fins.map (·.π)) (List.replicate fins.length K)))) ≤
      WithZero.exp (-(K : ℤ)) := by
  have hdvd := pi_pow_dvd_piPow fins (List.replicate fins.length K) k hk (by simpa using hk)
  simp only [List.getElem_replicate] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, map_mul, Valuation.map_mul, map_pow, Valuation.map_pow]
  have h1 : v.valuation (FF C) (ιA (CPolynomial.toPoly fins[k].π)) ≤ WithZero.exp (-1) := by
    rw [show ιA (CPolynomial.toPoly fins[k].π) = algebraMap (OC C) (FF C)
      (algebraMap (Polynomial ℚ) (OC C) (CPolynomial.toPoly fins[k].π)) from rfl,
      HeightOneSpectrum.valuation_of_algebraMap]
    exact le_exp_neg_one_of_lt_one ((v.intValuation_lt_one_iff_mem _).2 hmem)
  calc v.valuation (FF C) (ιA (CPolynomial.toPoly fins[k].π)) ^ K * v.valuation (FF C) (ιA q)
      ≤ WithZero.exp (-1) ^ K * 1 := mul_le_mul' (pow_le_pow_left₀ zero_le h1 K) (val_poly_le_one v q)
    _ = WithZero.exp (-(K : ℤ)) := by rw [mul_one, ← WithZero.exp_nsmul]; congr 1; simp

/-- The witness of a listed finite place names a place over its fibre's `π`. -/
lemma listed_of_wdivFun_ne_of {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {s : WSupp} (hs : SuppFacts C B mc Bi mci s) {m : Mults} (v : HeightOneSpectrum (OC C))
    (h : wdivFun C s m (.inl v) ≠ 0) :
    ∃ k, ∃ hk : k < s.fins.length, algebraMap (Polynomial ℚ) (OC C) (CPolynomial.toPoly s.fins[k].π) ∈ v.asIdeal := by
  by_contra hno
  apply h
  refine wdivFun_inl_zero C v fun fw hfw w hw hP => hno ?_
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
  have hf := hs.fibs
  exact ⟨k, hk, pi_mem_of_placeIs ((checkFibre_spec (hf _ hfw)).1 w hw) hP⟩

lemma listed_of_wdivFun_ne {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {s : WSupp} (hs : checkSupp C B mc Bi mci s = true) {m : Mults} (v : HeightOneSpectrum (OC C))
    (h : wdivFun C s m (.inl v) ≠ 0) :
    ∃ k, ∃ hk : k < s.fins.length, algebraMap (Polynomial ℚ) (OC C) (CPolynomial.toPoly s.fins[k].π) ∈ v.asIdeal := by
  classical
  exact listed_of_wdivFun_ne_of (hs := checkSupp_facts _ hs) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (m := m) (v := v) (h := h)

/-- **Clearing the poles:** for `D = E + (a)` on a checked support, some `K` makes `Π π^K · a` and
`Π π^K · a⁻¹` integral. -/
lemma exists_clear_of {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {s : WSupp} (hs : SuppFacts C B mc Bi mci s) (mD mE : Mults)
    (D E : Divisor C) (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C)
    (ha : PrincipalRel C D E a) :
    ∃ K : ℕ, ιA (CPolynomial.toPoly (piPow (s.fins.map (·.π)) (List.replicate s.fins.length K))) * a ∈
        integralClosure (Polynomial ℚ) (FF C) ∧
      ιA (CPolynomial.toPoly (piPow (s.fins.map (·.π)) (List.replicate s.fins.length K))) * a⁻¹ ∈
        integralClosure (Polynomial ℚ) (FF C) := by
  classical
  set K := (D.support ∪ E.support).sup fun p => (D p - E p).natAbs with hK
  have hbound : ∀ p, (D p - E p).natAbs ≤ K := fun p => by
    by_cases hp : p ∈ D.support ∪ E.support
    · exact Finset.le_sup (f := fun p => (D p - E p).natAbs) hp
    · simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hp
      rw [hp.1, hp.2]; simp
  set δ := ιA (CPolynomial.toPoly (piPow (s.fins.map (·.π)) (List.replicate s.fins.length K)))
  have hval : ∀ v : HeightOneSpectrum (OC C), v.valuation (FF C) a = WithZero.exp (E (.inl v) - D (.inl v)) :=
    fun v => ha.2 (.inl v)
  -- the bound at one place, for `t = E − D` (for `a`) or `D − E` (for `a⁻¹`)
  have key : ∀ (v : HeightOneSpectrum (OC C)) (t : ℤ), t.natAbs ≤ K →
      (t ≠ 0 → wdivFun C s mD (.inl v) ≠ 0 ∨ wdivFun C s mE (.inl v) ≠ 0) →
      v.valuation (FF C) δ * WithZero.exp t ≤ 1 := by
    intro v t htK hlist
    by_cases ht : t ≤ 0
    · calc v.valuation (FF C) δ * WithZero.exp t ≤ 1 * 1 :=
            mul_le_mul' (val_poly_le_one v _) (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; exact ht)
        _ = 1 := one_mul 1
    · have hne : t ≠ 0 := by omega
      obtain ⟨k, hk, hmem⟩ : ∃ k, ∃ hk : k < s.fins.length,
          algebraMap (Polynomial ℚ) (OC C) (CPolynomial.toPoly s.fins[k].π) ∈ v.asIdeal := by
        rcases hlist hne with h | h
        · exact listed_of_wdivFun_ne_of hs v h
        · exact listed_of_wdivFun_ne_of hs v h
      calc v.valuation (FF C) δ * WithZero.exp t ≤ WithZero.exp (-(K : ℤ)) * WithZero.exp t :=
            mul_le_mul' (val_piPow_le s.fins K k hk v hmem) le_rfl
        _ ≤ 1 := by rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have hlistD : ∀ v : HeightOneSpectrum (OC C), D (.inl v) - E (.inl v) ≠ 0 →
      wdivFun C s mD (.inl v) ≠ 0 ∨ wdivFun C s mE (.inl v) ≠ 0 := fun v h => by
    rw [← hD, ← hE]; by_contra hc; push Not at hc; apply h; rw [hc.1, hc.2]; simp
  refine ⟨K, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) (δ * a) fun v => by
      rw [Valuation.map_mul, hval v]
      exact key v _ (by rw [← Int.natAbs_neg]; simpa using hbound (.inl v))
        (fun h => hlistD v (by omega))
    rw [← hz]; exact z.2
  · obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) (δ * a⁻¹) fun v => by
      rw [Valuation.map_mul, Valuation.map_inv, hval v, ← WithZero.exp_neg, neg_sub]
      exact key v _ (hbound (.inl v)) (hlistD v)
    rw [← hz]; exact z.2

lemma exists_clear {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {s : WSupp} (hs : checkSupp C B mc Bi mci s = true) (mD mE : Mults)
    (D E : Divisor C) (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C)
    (ha : PrincipalRel C D E a) :
    ∃ K : ℕ, ιA (CPolynomial.toPoly (piPow (s.fins.map (·.π)) (List.replicate s.fins.length K))) * a ∈
        integralClosure (Polynomial ℚ) (FF C) ∧
      ιA (CPolynomial.toPoly (piPow (s.fins.map (·.π)) (List.replicate s.fins.length K))) * a⁻¹ ∈
        integralClosure (Polynomial ℚ) (FF C) := by
  classical
  exact exists_clear_of (hs := checkSupp_facts _ hs) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (mD := mD) (mE := mE) (D := D) (E := E) (hD := hD) (hE := hE) (a := a) (ha := ha)

end Clear

section FinRead

/-- A `sord` reading equals the true order when that order lies below both precisions. -/
lemma sord_eq_of_order {μ : PQ} (hμ : (CPolynomial.toPoly μ).Monic) {L T : ℕ} {s : List PQ}
    {S : PowerSeries (Kμ μ)} (hS : Approx μ L s S) {o : ℕ} (ho : S.order = o) (hL : o < L) (hT : o < T) :
    sord μ T s = o := by
  obtain ⟨h1, h2⟩ := PowerSeries.order_eq_nat.1 ho
  obtain ⟨hs0, hs1⟩ := sord_spec μ T s
  rcases lt_trichotomy (sord μ T s) o with hlt | heq | hgt
  · exfalso
    apply hs1 (by omega)
    rw [← ev_nred_eq_zero hμ, ev_nred hμ, hS _ (by omega)]
    exact h2 _ hlt
  · exact heq
  · exfalso
    apply h1
    rw [← hS o hL, ← ev_nred hμ, hs0 o hgt, map_zero]

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}
  (hmax : BasisFacts C B mc) {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

include hmax hμm in
/-- **`ordFin` returns an order** once the true orders of `ρ(Π den)`, `ρ(δ)`, `σ(z_u)` and the
ramification `e` fit below the precision. -/
lemma ordFin_some (δ : PQ) (u : List PQ) {oD oδ oZ : ℕ}
    (hD : (rhoW w (CPolynomial.toPoly (denExcept B C.n C.n))).order = oD)
    (hd : (rhoW w (CPolynomial.toPoly δ)).order = oδ)
    (hz : (sigmaW hε (zOC hmax u)).order = oZ) (hlt : oD + oδ + oZ + w.e < w.ys.length) :
    ∃ t, ordFin C B δ w u = some t := by
  set T := max (w.M + 1) (w.ys.length + 1) with hT
  have hsD : sord w.μ T (sevalQ w.μ T (denExcept B C.n C.n) (w.xs T)) = oD :=
    sord_eq_of_order hμm (approx_sevalQ hμm le_rfl _ (approx_xs w T)) hD (by omega) (by omega)
  have hsd : sord w.μ T (sevalQ w.μ T δ (w.xs T)) = oδ :=
    sord_eq_of_order hμm (approx_sevalQ hμm le_rfl _ (approx_xs w T)) hd (by omega) (by omega)
  have hnum : (numTrue hmax hε u).order = ((oZ + oD : ℕ) : ℕ∞) := by
    rw [numTrue, PowerSeries.order_mul, hz]
    simp only [rhoW] at hD ⊢
    rw [hD]; push_cast; rfl
  have hsn : sord w.μ w.ys.length (w.elemSeries C B T u).1 = oZ + oD :=
    sord_eq_of_order hμm (approx_num hmax hμm hε u) hnum (by omega) (by omega)
  unfold ordFin finBand
  refine ⟨_, ite_eq_left_of_eq_true _ _ (eq_true ?_)⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [← hT, hsD, hsd, hsn]
  refine ⟨⟨⟨by omega, by omega⟩, by push_cast; omega⟩, by omega⟩

end FinRead

section Orders

open IsDedekindDomain

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)

/-- The order at a place of an integral element, as a natural number (presentation-free). -/
noncomputable def ordV (v : HeightOneSpectrum (OC C)) (a : OC C) : ℕ :=
  (-(WithZero.log (v.intValuation a))).toNat

include hε in
/-- The `t`-order of `σ(a)` is `ord_v(a)`, for any witness naming `v`. -/
lemma order_sigma (v : HeightOneSpectrum (OC C)) (hv : IsPlaceValuation C ε v.asIdeal)
    (a : OC C) (ha : a ≠ 0) : (sigmaW hε a).order = (ordV v a : ℕ∞) := by
  have hS : sigmaW hε a ≠ 0 := by
    intro h0
    apply ha
    have h1 := ofPS_sigma ε (rhoW w) (eps_algebraMap hε) a
    rw [show sigma ε (rhoW w) (eps_algebraMap hε) a = sigmaW hε a from rfl, h0, map_zero] at h1
    exact Subtype.ext ((map_eq_zero_iff ε ε.injective).1 h1.symm)
  obtain ⟨o, ho⟩ := ENat.ne_top_iff_exists.1 (PowerSeries.order_finite_iff_ne_zero.2 hS).ne
  have hot := orderTop_ofPS ho.symm
  have hεa : ε a.1 = HahnSeries.ofPowerSeries ℤ (Kμ w.μ) (sigmaW hε a) := (ofPS_sigma ε (rhoW w) (eps_algebraMap hε) a).symm
  have hne : ε a.1 ≠ 0 := by rw [hεa]; exact fun h => hS (HahnSeries.ofPowerSeries_injective (by rw [h, map_zero]))
  have hord : (ε a.1).order = o := by
    have := HahnSeries.order_eq_orderTop_of_ne_zero hne
    rw [hεa] at this ⊢
    rw [hot] at this
    exact_mod_cast this
  rw [← ho, ordV, intValuation_eq v hv (orderTop_nonneg hε) a ha, WithZero.log_exp, hord]
  simp

end Orders

section Bound

open IsDedekindDomain

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

local notation "ιO" => algebraMap (Polynomial ℚ) (OC C)

/-- The ramification `e` of a checked witness is the order of `π` at its place. -/
lemma e_eq_ordV {π : PQ} {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
    (pc : PlaceCheck C B π w) {ε : FF C →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C w (RingEquiv.refl _) ε)
    (v : HeightOneSpectrum (OC C)) (hv : IsPlaceValuation C ε v.asIdeal) :
    w.e = ordV v (ιO (CPolynomial.toPoly π)) := by
  have hπ0 : CPolynomial.toPoly π ≠ 0 := (irreducible_of_checkIrrQZ _ _ _ pc.πIrr).ne_zero
  have hne : ιO (CPolynomial.toPoly π) ≠ 0 := fun h =>
    hπ0 (algebraMap_OC_injective C (h.trans (map_zero _).symm))
  have h1 := order_sigma hε v hv _ hne
  rw [show sigmaW hε (ιO (CPolynomial.toPoly π)) = rhoW w (CPolynomial.toPoly π) from
    sigma_algebraMap ε (rhoW w) (eps_algebraMap hε) _] at h1
  have he : (rhoW w (CPolynomial.toPoly π)).order = (w.e : ℕ∞) := by
    refine PowerSeries.order_eq_nat.2 ⟨fun h0 => ?_, fun i hi => ?_⟩
    · have hdvd : PowerSeries.X ^ (w.e + 1) ∣ rhoW w (CPolynomial.toPoly π) := by
        rw [PowerSeries.X_pow_dvd_iff]
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
        · exact PowerSeries.X_pow_dvd_iff.1 ((X_pow_dvd_rho_pi pc w.e).2 le_rfl) i hlt
        · exact h0
      exact absurd ((X_pow_dvd_rho_pi pc (w.e + 1)).1 hdvd) (by omega)
    · exact PowerSeries.X_pow_dvd_iff.1 ((X_pow_dvd_rho_pi pc w.e).2 le_rfl) i hi
  rw [he] at h1
  exact_mod_cast h1

/-- **A witness of `v` long enough reads `ordFin`** (the bound is presentation-free: orders at `v`). -/
lemma ordFin_some_of_bound (hmax : BasisFacts C B mc) {π : PQ} {w : PlaceW}
    (hw : checkPlace C B π w = true) (v : HeightOneSpectrum (OC C)) (hP : PlaceIs C w v.asIdeal)
    (δ : PQ) (hδ : CPolynomial.toPoly δ ≠ 0) (u : List PQ) (hu : zOC hmax u ≠ 0)
    (hlen : ordV v (ιO (CPolynomial.toPoly (denExcept B C.n C.n))) + ordV v (ιO (CPolynomial.toPoly δ)) +
      ordV v (zOC hmax u) + ordV v (ιO (CPolynomial.toPoly π)) < w.ys.length) :
    ∃ t, ordFin C B δ w u = some t := by
  have pc := placeCheck_of hw
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm := monic_of_checkIrrQZ pc.μIrr
  obtain ⟨ε, hε, hv⟩ := hP
  have hden : CPolynomial.toPoly (denExcept B C.n C.n) ≠ 0 := toPoly_denAll_ne_zero hmax
  have hρ : ∀ p : Polynomial ℚ, p ≠ 0 → (rhoW w p).order = (ordV v (ιO p) : ℕ∞) := fun p hp => by
    rw [← sigma_algebraMap ε (rhoW w) (eps_algebraMap hε) p]
    exact order_sigma hε v hv _ (fun h => hp (algebraMap_OC_injective C (h.trans (map_zero _).symm)))
  refine ordFin_some hmax hμm hε δ u (hρ _ hden) (hρ _ hδ) (order_sigma hε v hv _ hu) ?_
  rw [e_eq_ordV pc hε v hv]
  exact hlen

end Bound

section InfRead

open IsDedekindDomain

variable {D : Curve} [Fact (Irreducible D.toPolyK)] {w : PlaceW} [Fact (Irreducible (CPolynomial.toPoly w.μ))]
  {ε : FF D →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion D w (RingEquiv.refl _) ε)

include hε in
/-- At a place named by a checked witness, `ord_t ε(z) = −log v(z)` for every `z ≠ 0`. -/
lemma orderTop_eq_log (v : HeightOneSpectrum (OC D)) (hv : IsPlaceValuation D ε v.asIdeal)
    (z : FF D) (hz : z ≠ 0) :
    (ε z).orderTop = ((-(WithZero.log (v.valuation (FF D) z)) : ℤ) : WithTop ℤ) := by
  have hint := orderTop_nonneg hε
  have h0 : v.valuation (FF D) z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  set k := WithZero.log (v.valuation (FF D) z)
  have hk : v.valuation (FF D) z = WithZero.exp k := (WithZero.exp_log h0).symm
  have h1 := (valuation_le_iff v hv hint z k).1 (le_of_eq hk)
  have h2 : ¬ v.valuation (FF D) z ≤ WithZero.exp (k - 1) := by
    rw [hk, WithZero.exp_le_exp]; omega
  rw [valuation_le_iff v hv hint z (k - 1)] at h2
  have hne : ε z ≠ 0 := (map_ne_zero_iff ε ε.injective).2 hz
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero hne] at h1 h2 ⊢
  have a : -k ≤ (ε z).order := by exact_mod_cast h1
  have b : ¬ -(k - 1) ≤ (ε z).order := fun h => h2 (by exact_mod_cast h)
  congr 1; omega

end InfRead

section InfBound

open IsDedekindDomain

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

/-- The power-basis element `ordInf` reads for `u` over `δ` (independent of the witness). -/
noncomputable def infElem (B : OrderBasis) (δ : PQ) (u : List PQ) : FF C.atInf :=
  vecL (powB C.atInf.n) C.atInf ((infCoords C B (u.map fun c => [c]) δ [0]).2.getD 0 [])

/-- **A witness at infinity long enough reads `ordInf`.** -/
lemma ordInf_some_of_bound (hmax : BasisFacts C B mc) {w : PlaceW}
    (hw : checkPlace C.atInf Bi pX w = true) (v : HeightOneSpectrum (OC C.atInf))
    (hP : PlaceIs C.atInf w v.asIdeal) (δ : PQ) (hδ : CPolynomial.toPoly δ ≠ 0) (u : List PQ)
    (hu : vecL B C u ≠ 0)
    (hlen : (-(WithZero.log (v.valuation (FF C.atInf) (infElem (C := C) B δ u)))).toNat < w.ys.length) :
    ∃ t, ordInf C B δ w u = some t := by
  have pc := placeCheck_of hw
  have : Fact (Irreducible (CPolynomial.toPoly w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
  have hμm := monic_of_checkIrrQZ pc.μIrr
  obtain ⟨ε, hε, hv⟩ := hP
  have hn0 : 0 < C.n := by have := (hmax.order).valid.2; omega
  have hid := phiInf_basis C hmax (u.map fun c => [c]) δ hδ [0] 0 hn0
  simp only [List.getD_cons_zero, zpow_zero, one_mul, vecL_colN_single] at hid
  set Q := δ * denExcept B C.n C.n
  have hQ : CPolynomial.toPoly Q ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  -- the element is nonzero
  have hA : infElem (C := C) B δ u ≠ 0 := by
    rw [infElem, ← hid]
    have hδA : ιA (CPolynomial.toPoly δ) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
    have hrec : CPolynomial.toPoly (recip Q Q.natDegree) ≠ 0 := fun h => by
      have := coeff_zero_recip Q hQ; rw [h] at this; simp at this
    refine mul_ne_zero (mul_ne_zero ?_ (zpow_ne_zero _ (xF_ne_zero C.atInf))) ?_
    · exact (map_ne_zero_iff _ (phiInf C).injective).2 (div_ne_zero hu hδA)
    · exact fun h => hrec (algebraMap_injective C.atInf (h.trans (map_zero _).symm))
  -- its order is presentation-free
  set A := (infCoords C B (u.map fun c => [c]) δ [0]).2.getD 0 [] with hAdef
  have hεA : ε (infElem (C := C) B δ u) = HahnSeries.ofPowerSeries ℤ (Kμ w.μ) (numP hε A) := eps_vecL_powB hε A
  have hS : numP hε A ≠ 0 := fun h0 => by
    have := hεA; rw [h0, map_zero] at this
    exact hA ((map_eq_zero_iff ε ε.injective).1 this)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (PowerSeries.order_finite_iff_ne_zero.2 hS).ne
  have h1 := orderTop_ofPS hm.symm
  rw [← hεA, orderTop_eq_log hε v hv _ hA] at h1
  have hmv : (-(WithZero.log (v.valuation (FF C.atInf) (infElem (C := C) B δ u)))).toNat = m := by
    have : (-(WithZero.log (v.valuation (FF C.atInf) (infElem (C := C) B δ u))) : ℤ) = m := by exact_mod_cast h1
    omega
  rw [hmv] at hlen
  -- the reading
  unfold ordInf
  have hAeq : A = (infCoords C B (u.map fun c => [c]) δ [0]).2.getD 0 [] := hAdef
  clear_value A
  generalize hic : infCoords C B (u.map fun c => [c]) δ [0] = SA at hAeq ⊢
  obtain ⟨S, As⟩ := SA
  simp only at hAeq ⊢
  rw [← hAeq]
  have hk := sord_eq_of_order hμm (approx_numP hμm hε (T := max (w.M + 1) (w.ys.length + 1)) (by omega) A)
    hm.symm hlen hlen
  refine ⟨_, ite_eq_left_of_eq_true _ _ (eq_true ?_)⟩
  exact lt_of_eq_of_lt hk hlen

end InfBound

section Positions

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis}
  {mci : MaxCert} {s : WSupp} {r : SRep}

lemma repS_fins_getElem (k : ℕ) (hk : k < (repS s r).fins.length) :
    (repS s r).fins[k] = repFibre (s.fins[k]'(by simpa [repS] using hk)) (r.fin.getD k none) := by
  simp [repS, List.getElem_mapIdx]

/-- A replaced support names, at each finite position, the place the original names there. -/
lemma repS_placeIs_fin_of (hs : SuppFacts C B mc Bi mci s) (hr : SuppFacts C B mc Bi mci (repS s r))
    (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length) :
    ∃ hi' : i < ((repS s r).fins[k]'(by simpa [repS] using hk)).places.length, ∀ P : Ideal (OC C),
      PlaceIs C (((repS s r).fins[k]'(by simpa [repS] using hk)).places[i]) P ↔ PlaceIs C (s.fins[k].places[i]) P := by
  have hB_basis := hs.fin
  have hB_span := hs.span
  have hf := hs.fibs
  have hf' := hr.fibs
  have hk' : k < (repS s r).fins.length := by simpa [repS] using hk
  have hnew := hf' _ (List.getElem_mem hk')
  have hold := hf _ (List.getElem_mem hk)
  rw [repS_fins_getElem k hk'] at hnew ⊢
  rcases ho : r.fin.getD k none with _ | ps
  · simp only [repFibre]
    exact ⟨hi, fun P => trivial⟩
  · rw [ho] at hnew
    obtain ⟨hlen, hiff⟩ := rep_placeIs_of B mc (hB_basis) _ ps hold hnew
    refine ⟨by simp only [repFibre]; omega, fun P => ?_⟩
    have := hiff ⟨i, by omega⟩ P
    simpa [repFibre] using this

lemma repS_placeIs_fin (hs : checkSupp C B mc Bi mci s = true) (hr : checkSupp C B mc Bi mci (repS s r) = true)
    (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length) :
    ∃ hi' : i < ((repS s r).fins[k]'(by simpa [repS] using hk)).places.length, ∀ P : Ideal (OC C),
      PlaceIs C (((repS s r).fins[k]'(by simpa [repS] using hk)).places[i]) P ↔ PlaceIs C (s.fins[k].places[i]) P := by
  classical
  exact repS_placeIs_fin_of (hs := checkSupp_facts _ hs) (hr := checkSupp_facts _ hr) (k := k) (hk := hk) (i := i) (hi := hi)

/-- The same at infinity. -/
lemma repS_placeIs_inf_of (hs : SuppFacts C B mc Bi mci s) (hr : SuppFacts C B mc Bi mci (repS s r))
    (i : ℕ) (hi : i < s.inf.places.length) :
    ∃ hi' : i < (repS s r).inf.places.length, ∀ P : Ideal (OC C.atInf),
      PlaceIs C.atInf ((repS s r).inf.places[i]) P ↔ PlaceIs C.atInf (s.inf.places[i]) P := by
  have hBi_basis := hs.inf
  have hi0 := hs.fibInf
  have hi1 := hr.fibInf
  have hinf : (repS s r).inf = repFibre s.inf r.inf := rfl
  rw [hinf] at hi1 ⊢
  rcases ho : r.inf with _ | ps
  · simp only [repFibre]
    exact ⟨hi, fun P => trivial⟩
  · rw [ho] at hi1
    obtain ⟨hlen, hiff⟩ := rep_placeIs_of Bi mci hBi_basis _ ps hi0 hi1
    refine ⟨by simp only [repFibre]; omega, fun P => ?_⟩
    have := hiff ⟨i, by omega⟩ P
    simpa [repFibre] using this

lemma repS_placeIs_inf (hs : checkSupp C B mc Bi mci s = true) (hr : checkSupp C B mc Bi mci (repS s r) = true)
    (i : ℕ) (hi : i < s.inf.places.length) :
    ∃ hi' : i < (repS s r).inf.places.length, ∀ P : Ideal (OC C.atInf),
      PlaceIs C.atInf ((repS s r).inf.places[i]) P ↔ PlaceIs C.atInf (s.inf.places[i]) P := by
  classical
  exact repS_placeIs_inf_of (hs := checkSupp_facts _ hs) (hr := checkSupp_facts _ hr) (i := i) (hi := hi)

/-- Multiplicity shapes carry over to a replaced support. -/
lemma checkMults_repS_of (hs : SuppFacts C B mc Bi mci s) (hr : SuppFacts C B mc Bi mci (repS s r))
    {m : Mults} (hm : checkMults s m = true) : checkMults (repS s r) m = true := by
  obtain ⟨h1, h2, h3⟩ := checkMults_spec hm
  simp only [checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  refine ⟨⟨by simpa [repS] using h1, fun fm hfm => ?_⟩, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfm
    simp only [List.getElem_zip]
    have hk1 : k < (repS s r).fins.length := by simp at hk; omega
    have hk0 : k < s.fins.length := by simpa [repS] using hk1
    have hf := hs.fibs
    have hB_basis := hs.fin
    have hB_span := hs.span
    have hlen : ((repS s r).fins[k]).places.length = s.fins[k].places.length := by
      have hf' := hr.fibs
      exact fib_len_eq (hB_basis) _ _
        (by rw [repS_fins_getElem k hk1, repFibre_π]) (hf _ (List.getElem_mem hk0)) (hf' _ (List.getElem_mem hk1))
    have := h2 k hk0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    rw [this, hlen]
  · have hBi_basis := hs.inf
    have hi0 := hs.fibInf
    have hi1 := hr.fibInf
    rw [h3]
    exact (fib_len_eq (hBi_basis) _ _ (by rw [show (repS s r).inf = repFibre s.inf r.inf from rfl, repFibre_π]) hi0 hi1).symm

lemma checkMults_repS (hs : checkSupp C B mc Bi mci s = true) (hr : checkSupp C B mc Bi mci (repS s r) = true)
    {m : Mults} (hm : checkMults s m = true) : checkMults (repS s r) m = true := by
  classical
  exact checkMults_repS_of (hs := checkSupp_facts _ hs) (hr := checkSupp_facts _ hr) (m := m) (hm := hm)

end Positions

section Values

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis}
  {mci : MaxCert} {s : WSupp}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- A returned `ordFin` at a listed finite position is `mD − mE` there. -/
lemma ordFin_value_of (hs : SuppFacts C B mc Bi mci s) {mD mE : Mults}
    (hmD : checkMults s mD = true) (hmE : checkMults s mE = true) (D E : Divisor C)
    (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C) (ha : PrincipalRel C D E a)
    (δ : PQ) (hδ : CPolynomial.toPoly δ ≠ 0) (u : List PQ) (hua : vecL B C u = ιA (CPolynomial.toPoly δ) * a)
    (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length) (t : ℤ)
    (hO : ordFin C B δ (s.fins[k].places[i]) u = some t) :
    t = (mD.fin.getD k []).getD i 0 - (mE.fin.getD k []).getD i 0 := by
  have hB_basis := hs.fin
  have hB_span := hs.span
  have hfib := hs.fibs
  have hmax := hB_basis
  have hfwk := hfib _ (List.getElem_mem hk)
  obtain ⟨v₀, ε₀, hε₀, -, huniq, hbr⟩ := val_bridge_of C B mc hB_basis s.fins[k] hfwk ⟨i, hi⟩
  have hPl : PlaceIs C s.fins[k].places[i] v₀.asIdeal := (huniq v₀).2 rfl
  have pcw := placeCheck_of ((checkFibre_spec hfwk).1 _ (List.getElem_mem hi))
  have : Fact (Irreducible (CPolynomial.toPoly s.fins[k].places[i].μ)) :=
    ⟨irreducible_of_checkIrrQZ _ _ _ pcw.μIrr⟩
  have hord := ord_of_ordFin hmax (monic_of_checkIrrQZ pcw.μIrr) hε₀ hδ hO
  have hδA : ιA (CPolynomial.toPoly δ) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  have haeq : vecL B C u / ιA (CPolynomial.toPoly δ) = a := by
    rw [hua, mul_div_cancel_left₀ _ hδA]
  rw [haeq] at hord
  have hval := val_eq_of_bridge (x := Place.val C (.inl v₀) a) (t := t) (fun j => by rw [hbr, hord])
  rw [ha.2 (.inl v₀), congrFun hD, congrFun hE, wdivFun_inl_of C hs hmD k hk i hi v₀ hPl,
    wdivFun_inl_of C hs hmE k hk i hi v₀ hPl, WithZero.exp_inj] at hval
  omega

lemma ordFin_value (hs : checkSupp C B mc Bi mci s = true) {mD mE : Mults}
    (hmD : checkMults s mD = true) (hmE : checkMults s mE = true) (D E : Divisor C)
    (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C) (ha : PrincipalRel C D E a)
    (δ : PQ) (hδ : CPolynomial.toPoly δ ≠ 0) (u : List PQ) (hua : vecL B C u = ιA (CPolynomial.toPoly δ) * a)
    (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length) (t : ℤ)
    (hO : ordFin C B δ (s.fins[k].places[i]) u = some t) :
    t = (mD.fin.getD k []).getD i 0 - (mE.fin.getD k []).getD i 0 := by
  classical
  exact ordFin_value_of (hs := checkSupp_facts _ hs) (mD := mD) (mE := mE) (hmD := hmD) (hmE := hmE) (D := D) (E := E) (hD := hD) (hE := hE) (a := a) (ha := ha) (δ := δ) (hδ := hδ) (u := u) (hua := hua) (k := k) (hk := hk) (i := i) (hi := hi) (t := t) (hO := hO)

/-- A returned `ordInf` at a listed infinite position is `mD − mE` there. -/
lemma ordInf_value_of (hs : SuppFacts C B mc Bi mci s) {mD mE : Mults}
    (hmD : checkMults s mD = true) (hmE : checkMults s mE = true) (D E : Divisor C)
    (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C) (ha : PrincipalRel C D E a)
    (δ : PQ) (hδ : CPolynomial.toPoly δ ≠ 0) (u : List PQ) (hua : vecL B C u = ιA (CPolynomial.toPoly δ) * a)
    (i : ℕ) (hi : i < s.inf.places.length) (t : ℤ)
    (hO : ordInf C B δ (s.inf.places[i]) u = some t) :
    t = mD.inf.getD i 0 - mE.inf.getD i 0 := by
  have hB_basis := hs.fin
  have hB_span := hs.span
  have hBi_basis := hs.inf
  have hfi := hs.fibInf
  have hπ := hs.piInf
  have hmax := hB_basis
  obtain ⟨w₀, ε₀, hε₀, -, huniq, hbr⟩ := val_bridge_inf_of C Bi mci hBi_basis s.inf hπ hfi ⟨i, hi⟩
  have hPl : PlaceIs C.atInf s.inf.places[i] w₀.1.asIdeal := (huniq w₀).2 rfl
  have pcw : PlaceCheck C.atInf Bi pX s.inf.places[i] := by
    have := placeCheck_of ((checkFibre_spec hfi).1 _ (List.getElem_mem hi)); rwa [hπ] at this
  have : Fact (Irreducible (CPolynomial.toPoly s.inf.places[i].μ)) :=
    ⟨irreducible_of_checkIrrQZ _ _ _ pcw.μIrr⟩
  have hδA : ιA (CPolynomial.toPoly δ) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  have haeq : vecL B C u / ιA (CPolynomial.toPoly δ) = a := by
    rw [hua, mul_div_cancel_left₀ _ hδA]
  unfold ordInf at hO
  generalize hic : infCoords C B (u.map fun c => [c]) δ [0] = SA at hO
  obtain ⟨S, As⟩ := SA
  simp only at hO
  split_ifs at hO with hk
  rw [Option.some_inj] at hO
  set Q := δ * denExcept B C.n C.n
  have hQ : CPolynomial.toPoly Q ≠ 0 := by
    rw [CPolynomial.toPoly_mul]; exact mul_ne_zero hδ (toPoly_denAll_ne_zero hmax)
  have hn0 : 0 < C.n := by have := (hmax.order).valid.2; omega
  have hid := phiInf_basis C hmax (u.map fun c => [c]) δ hδ [0] 0 hn0
  rw [hic] at hid
  simp only [List.getD_cons_zero, zpow_zero, one_mul, vecL_colN_single] at hid
  rw [haeq] at hid
  have hord := ord_inf_exact (monic_of_checkIrrQZ pcw.μIrr) hε₀ pcw a S (As.getD 0 [])
    _ (coeff_zero_recip Q hQ) hid hk
  rw [hO] at hord
  have hval := val_eq_of_bridge (x := Place.val C (.inr w₀) a) (t := t) (fun j => by rw [hbr, hord])
  rw [ha.2 (.inr w₀), congrFun hD, congrFun hE, wdivFun_inr_of C hs hmD i hi w₀ hPl,
    wdivFun_inr_of C hs hmE i hi w₀ hPl, WithZero.exp_inj] at hval
  omega

lemma ordInf_value (hs : checkSupp C B mc Bi mci s = true) {mD mE : Mults}
    (hmD : checkMults s mD = true) (hmE : checkMults s mE = true) (D E : Divisor C)
    (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C) (ha : PrincipalRel C D E a)
    (δ : PQ) (hδ : CPolynomial.toPoly δ ≠ 0) (u : List PQ) (hua : vecL B C u = ιA (CPolynomial.toPoly δ) * a)
    (i : ℕ) (hi : i < s.inf.places.length) (t : ℤ)
    (hO : ordInf C B δ (s.inf.places[i]) u = some t) :
    t = mD.inf.getD i 0 - mE.inf.getD i 0 := by
  classical
  exact ordInf_value_of (hs := checkSupp_facts _ hs) (mD := mD) (mE := mE) (hmD := hmD) (hmE := hmE) (D := D) (E := E) (hD := hD) (hE := hE) (a := a) (ha := ha) (δ := δ) (hδ := hδ) (u := u) (hua := hua) (i := i) (hi := hi) (t := t) (hO := hO)

end Values

lemma mem_zip_zip {α β γ : Type*} {l1 : List α} {l2 : List β} {l3 : List γ} {x : (α × β) × γ}
    (h : x ∈ (l1.zip l2).zip l3) : ∃ k, ∃ (h1 : k < l1.length) (h2 : k < l2.length) (h3 : k < l3.length),
      x = ((l1[k], l2[k]), l3[k]) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  simp only [List.length_zip] at hk
  refine ⟨k, by omega, by omega, by omega, ?_⟩
  simp [List.getElem_zip]

section Main

open IsDedekindDomain

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)
local notation "ιO" => algebraMap (Polynomial ℚ) (OC C)

/-- **C4-S1 (`checkPrin` complete at sufficient precision).** If `D = E + (a)` on a checked
support (and `mc.one` has at most `n` entries, v3: `checkPrin` compares lengths, `checkMax` does
not), then past some precision `N₀` every checked re-witnessing of the support has a
principal-divisor certificate that `checkPrin` accepts. (With C0-S3 such re-witnessings exist
for every `N₀`.) -/
theorem checkPrin_complete_of (B : OrderBasis)
    (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : SuppFacts C B mc Bi mci s) (hone : mc.one.length ≤ C.n) (mD mE : Mults)
    (hmD : checkMults s mD = true) (hmE : checkMults s mE = true)
    (D E : Divisor C) (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C)
    (ha : PrincipalRel C D E a) :
    ∃ N₀ : ℕ, ∀ r : SRep, SuppFacts C B mc Bi mci (repS s r) →
      precAtLeast (repS s r) N₀ = true → ∃ pc : PCert, checkPrinRest C B mc (repS s r) mD mE pc = true := by
  classical
  have hB := hs.fin
  have hBi := hs.inf
  have hf := hs.fibs
  have hfi := hs.fibInf
  have hπ := hs.piInf
  have hmax := hB
  obtain ⟨K, hz, hz'⟩ := exists_clear_of hs mD mE D E hD hE a ha
  set δ := piPow (s.fins.map (·.π)) (List.replicate s.fins.length K) with hδdef
  have hδ : CPolynomial.toPoly δ ≠ 0 := toPoly_piPow_ne_zero hmax s.fins hf _
  have hδA : ιA (CPolynomial.toPoly δ) ≠ 0 := fun h => hδ (algebraMap_injective C (h.trans (map_zero _).symm))
  obtain ⟨u, hul, hu⟩ := exists_coords_of hB hs.span _ hz
  obtain ⟨u', hul', hu'⟩ := exists_coords_of hB hs.span _ hz'
  have hvu : vecL B C u ≠ 0 := by rw [hu]; exact mul_ne_zero hδA ha.1
  have hzu : zOC hmax u ≠ 0 := fun h => hvu (congrArg Subtype.val h)
  -- the places of `s`, and the bounds there
  have hfinP : ∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length),
      ∃ v : HeightOneSpectrum (OC C), PlaceIs C s.fins[k].places[i] v.asIdeal := fun k hk i hi => by
    obtain ⟨v, -, -, -, huniq, -⟩ := val_bridge_of C B mc hB s.fins[k] (hf _ (List.getElem_mem hk)) ⟨i, hi⟩
    exact ⟨v, (huniq v).2 rfl⟩
  choose V hV using hfinP
  have hinfP : ∀ i (hi : i < s.inf.places.length),
      ∃ v : HeightOneSpectrum (OC C.atInf), PlaceIs C.atInf s.inf.places[i] v.asIdeal := fun i hi => by
    obtain ⟨w, -, -, -, huniq, -⟩ := val_bridge_inf_of C Bi mci hBi s.inf hπ hfi ⟨i, hi⟩
    exact ⟨w.1, (huniq w).2 rfl⟩
  choose W hW using hinfP
  let bF : ℕ → ℕ → ℕ := fun k i =>
    if h : k < s.fins.length then if h' : i < s.fins[k].places.length then
      ordV (V k h i h') (ιO (CPolynomial.toPoly (denExcept B C.n C.n))) +
        ordV (V k h i h') (ιO (CPolynomial.toPoly δ)) + ordV (V k h i h') (zOC hmax u) +
        ordV (V k h i h') (ιO (CPolynomial.toPoly s.fins[k].π)) + 1 else 0 else 0
  let bI : ℕ → ℕ := fun i =>
    if h : i < s.inf.places.length then
      (-(WithZero.log ((W i h).valuation (FF C.atInf) (infElem (C := C) B δ u)))).toNat + 1 else 0
  set N₀ := (∑ k ∈ Finset.range s.fins.length, ∑ i ∈ Finset.range (s.fins.getD k default).places.length,
    bF k i) + ∑ i ∈ Finset.range s.inf.places.length, bI i with hN₀
  have hbF : ∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length), bF k i ≤ N₀ := by
    intro k hk i hi
    have hk' : k ∈ Finset.range s.fins.length := Finset.mem_range.2 hk
    have hi' : i ∈ Finset.range (s.fins.getD k default).places.length := by
      rw [Finset.mem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]; exact hi
    calc bF k i ≤ ∑ i ∈ Finset.range (s.fins.getD k default).places.length, bF k i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi'
      _ ≤ ∑ k ∈ Finset.range s.fins.length, ∑ i ∈ Finset.range (s.fins.getD k default).places.length, bF k i :=
          Finset.single_le_sum (f := fun k => ∑ i ∈ Finset.range (s.fins.getD k default).places.length, bF k i)
            (fun _ _ => Nat.zero_le _) hk'
      _ ≤ N₀ := Nat.le_add_right _ _
  have hbI : ∀ i (hi : i < s.inf.places.length), bI i ≤ N₀ := by
    intro i hi
    calc bI i ≤ ∑ i ∈ Finset.range s.inf.places.length, bI i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
      _ ≤ N₀ := Nat.le_add_left _ _
  refine ⟨N₀, fun r hr hprec => ?_⟩
  set s' := repS s r with hs'def
  have hf' := hr.fibs
  have hi' := hr.fibInf
  have hπ' := hr.piInf
  have hmD' := checkMults_repS_of hs hr hmD
  have hmE' := checkMults_repS_of hs hr hmE
  have hD' : ⇑D = wdivFun C s' mD := by rw [hD, wdivFun_repS_of B mc Bi mci s r mD hs hr]
  have hE' : ⇑E = wdivFun C s' mE := by rw [hE, wdivFun_repS_of B mc Bi mci s r mE hs hr]
  have hπs : s'.fins.map (·.π) = s.fins.map (·.π) := repS_map_π s r
  have hlen' : s'.fins.length = s.fins.length := by simp [hs'def, repS]
  have hδ' : piPow (s'.fins.map (·.π)) (List.replicate s'.fins.length K) = δ := by rw [hπs, hlen']
  simp only [precAtLeast, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hprec
  obtain ⟨hpF, hpI⟩ := hprec
  refine ⟨⟨u, List.replicate s'.fins.length K, u', List.replicate s'.fins.length K⟩, ?_⟩
  unfold checkPrinRest
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
  rw [hδ']
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hmD', hmE'⟩, hul⟩, hul'⟩, by simp⟩, by simp⟩, ?_⟩, ?_⟩, ?_⟩
  · -- the product
    simp only [leqN, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, decide_eq_true_eq]
    refine ⟨⟨fun i hi => ?_, by simp [prodCoords]⟩, by simpa [lscale] using hone⟩
    refine lget_eq_of_vecL_eq hmax ?_ i hi
    rw [show prodCoords C.n mc u u' = cmul mc C.n u u' from rfl, vecL_cmul hmax, vecL_lscale,
      vecL_one hmax, hu, hu', CPolynomial.toPoly_mul, map_mul, mul_one]
    have : a * a⁻¹ = 1 := mul_inv_cancel₀ ha.1
    calc ιA (CPolynomial.toPoly δ) * a * (ιA (CPolynomial.toPoly δ) * a⁻¹)
        = ιA (CPolynomial.toPoly δ) * ιA (CPolynomial.toPoly δ) * (a * a⁻¹) := by ring
      _ = _ := by rw [this, mul_one]
  · -- finite places
    intro fde hfde wde hwde
    obtain ⟨k, hk1, hk2, hk3, rfl⟩ := mem_zip_zip hfde
    obtain ⟨i, hi1, hi2, hi3, rfl⟩ := mem_zip_zip hwde
    simp only at hi1 hi2 hi3 ⊢
    have hk : k < s.fins.length := by omega
    obtain ⟨hi0, hiff⟩ := repS_placeIs_fin_of hs hr k hk i (by
      have := fib_len_eq hmax s'.fins[k] s.fins[k]
        (by rw [repS_fins_getElem k hk1, repFibre_π]) (hf' _ (List.getElem_mem hk1)) (hf _ (List.getElem_mem hk))
      omega)
    have hiS : i < s.fins[k].places.length := by
      have := fib_len_eq hmax s'.fins[k] s.fins[k]
        (by rw [repS_fins_getElem k hk1, repFibre_π]) (hf' _ (List.getElem_mem hk1)) (hf _ (List.getElem_mem hk))
      omega
    have hPl : PlaceIs C s'.fins[k].places[i] (V k hk i hiS).asIdeal := (hiff _).2 (hV k hk i hiS)
    have hcw : checkPlace C B s'.fins[k].π s'.fins[k].places[i] = true :=
      (checkFibre_spec (hf' _ (List.getElem_mem hk1))).1 _ (List.getElem_mem hi1)
    have hπk : s'.fins[k].π = s.fins[k].π := by rw [repS_fins_getElem k hk1, repFibre_π]
    have hlen : ordV (V k hk i hiS) (ιO (CPolynomial.toPoly (denExcept B C.n C.n))) +
        ordV (V k hk i hiS) (ιO (CPolynomial.toPoly δ)) + ordV (V k hk i hiS) (zOC hmax u) +
        ordV (V k hk i hiS) (ιO (CPolynomial.toPoly s'.fins[k].π)) < s'.fins[k].places[i].ys.length := by
      have h1 := hbF k hk i hiS
      have h2 := hpF _ (List.getElem_mem hk1) _ (List.getElem_mem hi1)
      simp only [bF, hk, hiS, ↓reduceDIte] at h1
      rw [hπk]
      omega
    obtain ⟨t, ht⟩ := ordFin_some_of_bound hmax hcw _ hPl δ hδ u hzu hlen
    rw [ht, ordFin_value_of hr hmD' hmE' D E hD' hE' a ha δ hδ u hu k hk1 i hi1 t ht]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2, List.getElem?_eq_getElem hk3,
      Option.getD_some, List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hi3]
  · -- infinite places
    intro x hx
    obtain ⟨i, hi1, hi2, hi3, rfl⟩ := mem_zip_zip hx
    simp only at hi1 hi2 hi3 ⊢
    have hinf : s'.inf = repFibre s.inf r.inf := rfl
    have hlenI : s'.inf.places.length = s.inf.places.length :=
      fib_len_eq (hBi) s.inf s'.inf (by rw [hinf, repFibre_π]) hfi hi'
    have hiS : i < s.inf.places.length := by omega
    obtain ⟨_, hiff⟩ := repS_placeIs_inf_of hs hr i hiS
    have hPl : PlaceIs C.atInf s'.inf.places[i] (W i hiS).asIdeal := (hiff _).2 (hW i hiS)
    have hcw : checkPlace C.atInf Bi pX s'.inf.places[i] = true := by
      have := (checkFibre_spec hi').1 _ (List.getElem_mem hi1); rwa [hπ'] at this
    have hlen : (-(WithZero.log ((W i hiS).valuation (FF C.atInf) (infElem (C := C) B δ u)))).toNat <
        s'.inf.places[i].ys.length := by
      have h1 := hbI i hiS
      have h2 := hpI _ (List.getElem_mem hi1)
      simp only [bI, hiS, ↓reduceDIte] at h1
      omega
    obtain ⟨t, ht⟩ := ordInf_some_of_bound hmax hcw _ hPl δ hδ u hvu hlen
    rw [ht, ordInf_value_of hr hmD' hmE' D E hD' hE' a ha δ hδ u hu i hi1 t ht]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, List.getElem?_eq_getElem hi3,
      Option.getD_some]

theorem checkPrin_complete (B : OrderBasis)
    (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (hs : checkSupp C B mc Bi mci s = true) (hone : mc.one.length ≤ C.n) (mD mE : Mults)
    (hmD : checkMults s mD = true) (hmE : checkMults s mE = true)
    (D E : Divisor C) (hD : ⇑D = wdivFun C s mD) (hE : ⇑E = wdivFun C s mE) (a : FF C)
    (ha : PrincipalRel C D E a) :
    ∃ N₀ : ℕ, ∀ r : SRep, checkSupp C B mc Bi mci (repS s r) = true →
      precAtLeast (repS s r) N₀ = true → ∃ pc : PCert, checkPrin C B mc Bi mci (repS s r) mD mE pc = true := by
  obtain ⟨N₀, hN⟩ := checkPrin_complete_of (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s)
    (hs := checkSupp_facts _ hs) (hone := hone) (mD := mD) (mE := mE) (hmD := hmD) (hmE := hmE)
    (D := D) (E := E) (hD := hD) (hE := hE) (a := a) (ha := ha)
  refine ⟨N₀, fun r hr hprec => ?_⟩
  obtain ⟨pc, hpc⟩ := hN r (checkSupp_facts _ hr) hprec
  exact ⟨pc, by rw [checkPrin_eq, hr, hpc]; rfl⟩

end Main

section Tor

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

lemma extS_nil (s : WSupp) : extS s [] = s := by simp [extS]

lemma extD_nil (D : Mults) : extD D [] = D := by simp [extD]

lemma checkMults_scaleM {s : WSupp} {m : Mults} (k : ℤ) (h : checkMults s m = true) :
    checkMults s (scaleM k m) = true := by
  simp only [checkMults, scaleM, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.length_map] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨h1, fun fm hfm => ?_⟩, h3⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
  simp only [List.length_zip, List.length_map] at hj
  have := h2 (s.fins[j]'(by omega), m.fin[j]'(by omega)) (List.mem_iff_getElem.2 ⟨j, by simp; omega, by simp⟩)
  simpa [List.getElem_zip] using this

/-- On a checked support every fibre passes `checkFibre`, so any replacement's old fibres do. -/
lemma checkRepOld_of_checkSupp_of {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {s : WSupp} (hs : SuppFacts C B mc Bi mci s) (r : SRep) :
    checkRepOld C B Bi s r = true := by
  have hf := hs.fibs
  have hfi := hs.fibInf
  simp only [checkRepOld, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true]
  refine ⟨fun i hi => Or.inr ?_, Or.inr hfi⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hf _ (List.getElem_mem hi)

lemma checkRepOld_of_checkSupp {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert}
    {s : WSupp} (hs : checkSupp C B mc Bi mci s = true) (r : SRep) :
    checkRepOld C B Bi s r = true := by
  classical
  exact checkRepOld_of_checkSupp_of (hs := checkSupp_facts _ hs) (B := B) (mc := mc) (Bi := Bi) (mci := mci) (s := s) (r := r)

/-- **C4-S2 (`checkTor5` complete).** On a checked `inp.s`, if `m·D` is principal (`m ≥ 1`), some
torsion certificate with that `m` passes. With G5-S4, `checkTor5` decides "`m·D` is principal". -/
theorem checkTor5_complete (inp : TorInput5) [Fact (Irreducible inp.C.toPolyK)]
    (hs : checkSupp inp.C inp.B inp.mc inp.Bi inp.mci inp.s = true)
    (hone : inp.mc.one.length ≤ inp.C.n) (hD : checkMults inp.s inp.D = true) (m : ℕ) (hm : 1 ≤ m)
    (E : Divisor inp.C) (a : FF inp.C)
    (hE : ⇑E = fun P => (m : ℤ) * wdivFun inp.C inp.s inp.D P) (ha : PrincipalRel inp.C E 0 a) :
    ∃ t : TCert5, t.m = m ∧ checkTor5 inp t = true := by
  have hE' : ⇑E = wdivFun inp.C inp.s (scaleM m inp.D) := by
    rw [hE]; funext P; rw [wdivFun_scaleM]
  have h0 : ⇑(0 : Divisor inp.C) = wdivFun inp.C inp.s (scaleM 0 inp.D) := by
    funext P; rw [wdivFun_scaleM]; simp
  obtain ⟨N₀, hN₀⟩ := checkPrin_complete inp.B inp.mc inp.Bi inp.mci inp.s hs hone
    (scaleM m inp.D) (scaleM 0 inp.D) (checkMults_scaleM _ hD) (checkMults_scaleM _ hD) E 0 hE' h0 a ha
  obtain ⟨r, hr, hp⟩ := exists_rep inp.B inp.mc inp.Bi inp.mci inp.s hs N₀
  obtain ⟨pc, hpc⟩ := hN₀ r hr hp
  refine ⟨⟨m, [], pc, r⟩, rfl, ?_⟩
  unfold checkTor5
  simp only [Bool.and_eq_true, decide_eq_true_eq, extS_nil, extD_nil]
  exact ⟨⟨checkRepOld_of_checkSupp hs r, hm⟩, by exact_mod_cast hpc⟩

end Tor

end Risch.G5
