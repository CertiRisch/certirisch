import Risch.AlgC.M1.PrinReadInf

/-!
# ADR 0054 stage M1e: `ordFin` is exact at a listed finite place under `precPFin` (for M1-S11)

For `u` with `vecL u = δ·z`, `δ = Π πⱼ^{aⱼ}`, and `z` of exact order `d` at the place: `oD = 0`
(the power basis), `oδ = e·aₖ` (`order_rhoW_piPow`), the numerator's order is `e·aₖ + d`, so with
`e·aₖ + d < N′` and `e·aₖ + e ≤ N′` (`precPFin`'s bounds) `ordFin` returns `d`.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

/-- The `π`'s of a support whose fibres check and are distinct are pairwise coprime (generalized in
place, ADR 0060 S3). -/
lemma pi_coprime_of_facts {C : Curve} [Fact (Irreducible C.toPolyK)] (hn2 : 2 ≤ C.n) (s : WSupp)
    (hfibs : ∀ fw ∈ s.fins, checkFibre C (powB C.n) fw = true)
    (hdist : ∀ i j, i < s.fins.length → j < s.fins.length → i ≠ j → (s.fins[i]?.map (·.π)).getD 0 ≠
      (s.fins[j]?.map (·.π)).getD 0)
    (k : ℕ) (hk : k < s.fins.length) (j : Fin s.fins.length) (hjk : j.1 ≠ k) :
    IsCoprime (tp s.fins[j].π) (tp s.fins[k].π) := by
  have hpi : ∀ j (hj : j < s.fins.length), (tp s.fins[j].π).Monic ∧ Irreducible (tp s.fins[j].π) := by
    intro j hj
    obtain ⟨hpl, hsum, -⟩ := checkFibre_spec (hfibs _ (List.getElem_mem hj))
    obtain ⟨w, hw⟩ : ∃ w, w ∈ s.fins[j].places := by
      by_contra hno
      push_neg at hno
      rw [List.eq_nil_iff_forall_not_mem.2 hno, List.map_nil, List.sum_nil] at hsum
      omega
    have pc' := placeCheck_of (hpl w hw)
    exact ⟨monic_of_checkIrrQZ pc'.πIrr, irreducible_of_checkIrrQZ _ _ _ pc'.πIrr⟩
  refine ((hpi j j.2).2.coprime_iff_not_dvd).2 fun hd => ?_
  have heq := Polynomial.eq_of_monic_of_associated (hpi j j.2).1 (hpi k hk).1
    ((hpi j j.2).2.associated_of_dvd (hpi k hk).2 hd)
  apply hdist j k j.2 hk hjk
  simp only [List.getElem?_eq_getElem j.2, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
  exact CPolynomial.toPoly_injective heq

/-- The `π`'s of a support passing `checkSuppP` are pairwise coprime. -/
lemma pi_coprime_of_checkSuppP (C : Curve) [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (s : WSupp)
    (hs : checkSuppP C s = true) (k : ℕ) (hk : k < s.fins.length) (j : Fin s.fins.length) (hjk : j.1 ≠ k) :
    IsCoprime (tp s.fins[j].π) (tp s.fins[k].π) :=
  pi_coprime_of_facts (infData_facts hS).choose_spec.2.1 s (checkSuppP_facts hs).fibs (checkSuppP_facts hs).dist k hk j hjk

/-- An exact valuation gives the exact `orderTop` through the bridge. -/
lemma orderTop_of_val {x : WithZero (Multiplicative ℤ)} {o : WithTop ℤ} (d : ℤ)
    (hx : x = WithZero.exp (-d)) (hbr : ∀ k : ℤ, x ≤ WithZero.exp k ↔ ((-k : ℤ) : WithTop ℤ) ≤ o) :
    o = (d : WithTop ℤ) := by
  have h1 : (d : WithTop ℤ) ≤ o := by have := (hbr (-d)).1 (by rw [hx]); simpa using this
  have h2 : ¬ ((d + 1 : ℤ) : WithTop ℤ) ≤ o := fun h => by
    have := (hbr (-(d + 1))).2 (by simpa using h)
    rw [hx, WithZero.exp_le_exp] at this; omega
  cases o with
  | top => exact absurd le_top h2
  | coe o =>
    rw [WithTop.coe_le_coe] at h1 h2; rw [WithTop.coe_inj]; omega

/-- **`ordFin` is exact** at a listed finite place, under `precPFin`'s bounds. -/
theorem ordFin_exact (C : Curve) [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true) (s : WSupp)
    (hs : checkSuppP C s = true) (k : ℕ) (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length)
    (aexp : List ℕ) (hlen : aexp.length = s.fins.length) (z : FF C) (d : ℤ) (u : List PQ)
    (hu : vecL (powB C.n) C u =
      algebraMap (Polynomial ℚ) (FF C) (tp (piPow (s.fins.map (·.π)) aexp)) * z)
    (hz : ∀ v : HeightOneSpectrum (OC C), PlaceIs C (s.fins[k].places[i]) v.asIdeal →
      Place.val C (.inl v) z = WithZero.exp (-d))
    (hb1 : ((aexp.getD k 0 * (s.fins[k].places[i]).e : ℕ) : ℤ) + d < (s.fins[k].places[i]).ys.length)
    (hb2 : aexp.getD k 0 * (s.fins[k].places[i]).e + (s.fins[k].places[i]).e ≤ (s.fins[k].places[i]).ys.length) :
    ordFin C (powB C.n) (piPow (s.fins.map (·.π)) aexp) (s.fins[k].places[i]) u = some d := by
  classical
  have hF := checkSuppP_facts hs
  have hmax := hF.fin
  set w := s.fins[k].places[i] with hwdef
  set δ := piPow (s.fins.map (·.π)) aexp with hδ
  set A := aexp.getD k 0 with hA
  have hfw := hF.fibs _ (List.getElem_mem hk)
  have hw := (checkFibre_spec hfw).1 w (List.getElem_mem hi)
  have pcw := placeCheck_of hw
  have : Fact (Irreducible (tp w.μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pcw.μIrr⟩
  have hμm := monic_of_checkIrrQZ pcw.μIrr
  obtain ⟨v, ε, hε, -, huniq, hbr⟩ := val_bridge_of C (powB C.n) (mcPow C) hmax s.fins[k] hfw ⟨i, hi⟩
  have hεw : IsExpansion C w (RingEquiv.refl _) ε := hε
  -- the orders
  have hδo := order_rhoW_piPow s.fins aexp hlen k hk pcw (pi_coprime_of_checkSuppP C hS s hs k hk)
  have hzo : (ε z).orderTop = (d : WithTop ℤ) := orderTop_of_val d (hz v ((huniq v).2 rfl)) (hbr z)
  have hδε : (ε (algebraMap (Polynomial ℚ) (FF C) (tp δ))).orderTop = ((w.e * A : ℕ) : WithTop ℤ) := by
    rw [eps_algebraMap hεw, orderTop_ofPS hδo]; rfl
  have hnumT : (HahnSeries.ofPowerSeries ℤ (Kμ w.μ) (numTrue hmax hεw u)).orderTop =
      ((((w.e * A : ℕ) : ℤ) + d : ℤ) : WithTop ℤ) := by
    rw [numTrue, denExcept_powB, CPolynomial.toPoly_one, map_one, mul_one, ofPS_sigma,
      show (zOC hmax u).1 = vecL (powB C.n) C u from rfl, hu, map_mul, HahnSeries.orderTop_mul, hδε, hzo]
    norm_cast
  obtain ⟨o, ho, hoeq⟩ : ∃ o : ℕ, (numTrue hmax hεw u).order = o ∧ (o : ℤ) = ((w.e * A : ℕ) : ℤ) + d := by
    cases h : (numTrue hmax hεw u).order with
    | top =>
      rw [PowerSeries.order_eq_top] at h
      rw [h, map_zero, HahnSeries.orderTop_zero] at hnumT
      exact absurd hnumT WithTop.top_ne_coe
    | coe o =>
      rw [orderTop_ofPS h, WithTop.coe_inj] at hnumT
      exact ⟨o, rfl, hnumT⟩
  set N := w.ys.length with hN
  set T := max (w.M + 1) (N + 1) with hT
  have hb2' : w.e * A + w.e ≤ N := by rw [mul_comm]; exact hb2
  have hb1' : ((w.e * A : ℕ) : ℤ) + d < N := by rw [mul_comm]; exact hb1
  -- the three readings
  have hkN : sord w.μ N (w.elemSeries C (powB C.n) T u).1 = o :=
    sord_eq_of_order hμm (approx_num hmax hμm hεw u) ho (by omega) (by omega)
  have hoD : sord w.μ T (sevalQ w.μ T (denExcept (powB C.n) C.n C.n) (w.xs T)) = 0 := by
    rw [denExcept_powB]
    exact sord_eq_of_order hμm (approx_sevalQ hμm le_rfl (1 : PQ) (approx_xs w T))
      (by rw [CPolynomial.toPoly_one, map_one, PowerSeries.order_one]; rfl) (by omega) (by omega)
  have hoδ : sord w.μ T (sevalQ w.μ T δ (w.xs T)) = w.e * A := by
    refine sord_eq_of_order hμm (approx_sevalQ hμm le_rfl δ (approx_xs w T)) ?_ (by rw [hT]; omega)
      (by rw [hT]; omega)
    exact hδo
  -- the answer
  unfold ordFin finBand
  simp only [sub_zero]
  rw [show (w.elemSeries C (powB C.n) T u).1 = (w.elemSeries C (powB C.n) (max (w.M + 1) (w.ys.length + 1)) u).1
    from rfl] at hkN
  rw [hoD, hoδ, hkN]
  rw [if_pos]
  · congr 1; push_cast; omega
  · simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
    push_cast; rw [mul_comm]; omega

end Risch.AlgC.M1
