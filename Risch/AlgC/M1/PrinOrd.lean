import Risch.AlgC.M1.PrinMat

/-!
# ADR 0054 stage M1e: the conditions read the valuations (M1-S11 completeness)

At a listed finite place `w`, the block `condVec C w t u` vanishes iff `ord_w (vecL u) ≥ t`
(`condVec_zero_iff_val`), for `t` within the place's precision.
-/

namespace Risch.AlgC.M1

open CompPoly Risch Risch.GC Risch.G5 Risch.Linear Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly
local notation "ofPS" => HahnSeries.ofPowerSeries ℤ

/-- The first `t` coefficients vanish iff the order is at least `t`. -/
lemma coeff_zero_iff_orderTop {K : Type} [Field K] (Q : PowerSeries K) (t : ℕ) :
    (∀ j < t, PowerSeries.coeff j Q = 0) ↔ ((t : ℤ) : WithTop ℤ) ≤ (ofPS K Q).orderTop := by
  cases h : Q.order with
  | top =>
    rw [PowerSeries.order_eq_top] at h
    subst h
    simp
  | coe o =>
    rw [orderTop_ofPS h, WithTop.coe_le_coe, Int.ofNat_le]
    obtain ⟨hc, hlt⟩ := PowerSeries.order_eq_nat.1 h
    constructor
    · intro hz
      by_contra hto
      exact hc (hz o (by omega))
    · intro hto j hj
      exact hlt j (by omega)

/-- **The conditions read the valuation.** At a listed place `w` with `t ≤ N`, `condVec C w t u`
vanishes iff `v(vecL u) ≤ exp (−t)`. -/
lemma condVec_zero_iff_val {C : Curve} [Fact (Irreducible C.toPolyK)] (hS : superM1 C = true)
    (s : WSupp) (hs : checkSuppP C s = true) (k : ℕ) (hk : k < s.fins.length) (i : ℕ)
    (hi : i < s.fins[k].places.length) (t : ℕ) (ht : t ≤ (s.fins[k].places[i]).ys.length) (u : List PQ)
    (v : HeightOneSpectrum (OC C)) (hv : PlaceIs C (s.fins[k].places[i]) v.asIdeal) :
    (∀ r, (condVec C (s.fins[k].places[i]) t u).getD r 0 = 0) ↔
      Place.val C (.inl v) (vecL (powB C.n) C u) ≤ WithZero.exp (-(t : ℤ)) := by
  have hF := checkSuppP_facts hs
  have hfw := hF.fibs _ (List.getElem_mem hk)
  have hw := (checkFibre_spec hfw).1 _ (List.getElem_mem hi)
  have pcw := placeCheck_of hw
  have : Fact (Irreducible (tp (s.fins[k].places[i]).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pcw.μIrr⟩
  obtain ⟨v0, ε, hε, -, huniq, hbr⟩ := val_bridge_of C (powB C.n) (mcPow C) hF.fin s.fins[k] hfw ⟨i, hi⟩
  have hvv : v = v0 := (huniq v).1 hv
  subst hvv
  have hεw : IsExpansion C (s.fins[k].places[i]) (RingEquiv.refl _) ε := hε
  rw [condVec_zero_iff hS _ _ hw hεw t ht u, coeff_zero_iff_orderTop, hbr, neg_neg]
  rw [numTrue, denExcept_powB, CPolynomial.toPoly_one, map_one, mul_one, ofPS_sigma]
  rfl

end Risch.AlgC.M1
