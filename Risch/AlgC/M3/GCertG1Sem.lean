import Risch.AlgC.M3.GCertG1

/-!
# ADR 0060 stage S5b2: the semantics of `gcertOf3`'s band reads (§11ak step 1)

At a checked place at infinity, `memInf` holds exactly when the element has order `≥ −m` (given the band precision):
`ord_of_memInfQ` (milestone 2's `ord_of_memInf` on ℚ) and milestone 1's `memInf_of_ord`.
-/

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Polynomial

section AtInf

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {Bi : OrderBasis} {w : PlaceW}
  [Fact (Irreducible (CPolynomial.toPoly w.μ))] (hμm : (CPolynomial.toPoly w.μ).Monic)
  {ε : FF C.atInf →+* LaurentSeries (Kμ w.μ)} (hε : IsExpansion C.atInf w (RingEquiv.refl _) ε)
  (pc : PlaceCheck C.atInf Bi pX w)

local notation "ιI" => algebraMap (Polynomial ℚ) (FF C.atInf)

include hμm pc hε in
/-- **K2∞ sound on ℚ** (milestone 2's `ord_of_memInf`): `memInf` gives order `≥ −m`. -/
lemma ord_of_memInfQ (b : FF C) (S : ℤ) (a : List PQ) (Qt : ℚ[X]) (hQ0 : Qt.coeff 0 ≠ 0)
    (hid : phiInf C b * xF C.atInf ^ S * ιI Qt = vecL (powB C.atInf.n) C.atInf a) {m : ℤ}
    (h : memInf C S w m a = true) :
    ((-m : ℤ) : WithTop ℤ) ≤ (ε (phiInf C b)).orderTop := by
  have hmul : ε (phiInf C b) * (ε (xF C.atInf) ^ S * ε (ιI Qt)) =
      HahnSeries.ofPowerSeries ℤ (Kμ w.μ) (numP hε a) := by
    rw [← map_zpow₀, ← map_mul, ← map_mul, ← mul_assoc, hid, eps_vecL_powB]
  simp only [memInf, infBand, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨hN, hz⟩ := h
  rw [orderTop_iff_of_mulL (orderTop_den hε pc S Qt hQ0) hmul]
  intro j hj
  have hjN : j < w.ys.length := by omega
  have hap := approx_numP hμm hε (T := max (w.M + 1) (w.ys.length + 1)) (by omega) a j hjN
  rw [← hap, ← ev_nred hμm]
  exact (congrArg (ev w.μ) (hz j (by omega))).trans (map_zero _)

include hμm pc hε in
/-- **The band read is exact** (given its precision): `memInf ↔ ord ≥ −m`. -/
lemma memInf_iff_ord (b : FF C) (S : ℤ) (a : List PQ) (Qt : ℚ[X]) (hQ0 : Qt.coeff 0 ≠ 0)
    (hid : phiInf C b * xF C.atInf ^ S * ιI Qt = vecL (powB C.atInf.n) C.atInf a) {m : ℤ}
    (hN : (w.e : ℤ) * S - m + w.e ≤ w.ys.length) :
    memInf C S w m a = true ↔ ((-m : ℤ) : WithTop ℤ) ≤ (ε (phiInf C b)).orderTop :=
  ⟨ord_of_memInfQ hμm hε pc b S a Qt hQ0 hid, fun h => memInf_of_ord hμm hε pc b S a Qt hQ0 hid h hN⟩

end AtInf

section Col

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

/-- The element `xⁱ·vⱼ` the band read of column `j` at exponent `i` is about (`vⱼ = vecL powB (colN N j)`). -/
noncomputable def colElt (C : Curve) [Fact (Irreducible C.toPolyK)] (N : Mat) (j : ℕ) (i : ℤ) : FF C :=
  xF C ^ i * vecL (powB C.n) C (colN N C.n j)

/-- **The truncated read of one column, intrinsically:** `memCol N j i` holds iff `xⁱ vⱼ` has value `≤ exp mₖ` at every
listed place at infinity (given the band precision at each), whatever the other columns' reads `d`. -/
lemma memCol_iff (hmax : BasisFacts C (powB C.n) (mcPow C)) (hBi : BasisFacts C.atInf (biInf C) (mcInf C))
    (W : FibreW) (hW : checkFibre C.atInf (biInf C) W = true) (hWπ : W.π = pX) (ms : List ℤ)
    (hms : ms.length = W.places.length) (N : Mat) (d : List ℤ) (hd : d.length = C.n) (j : ℕ) (hj : j < C.n) (i : ℤ)
    (hprec : ∀ k (hk : k < W.places.length), ((W.places.get ⟨k, hk⟩).e : ℤ) *
      (infCoords C (powB C.n) N 1 (d.set j i)).1 - ms.getD k 0 + (W.places.get ⟨k, hk⟩).e ≤
        (W.places.get ⟨k, hk⟩).ys.length) :
    memCol C W ms N d j i = true ↔ ∀ k (hk : k < W.places.length) (v : IsDedekindDomain.HeightOneSpectrum (OC C.atInf)),
      PlaceIs C.atInf (W.places.get ⟨k, hk⟩) v.asIdeal →
        v.valuation (FF C.atInf) (phiInf C (colElt C N j i)) ≤ WithZero.exp (ms.getD k 0) := by
  classical
  set SA := infCoords C (powB C.n) N 1 (d.set j i) with hSA
  have hδ : CPolynomial.toPoly (1 : PQ) ≠ 0 := by rw [CPolynomial.toPoly_one]; exact one_ne_zero
  have hQ : CPolynomial.toPoly ((1 : PQ) * denExcept (powB C.n) C.n C.n) ≠ 0 := by
    rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_one, one_mul]; exact toPoly_denAll_ne_zero hmax
  have hid := phiInf_basis C hmax N 1 hδ (d.set j i) j hj
  have hdj : (d.set j i).getD j 0 = i := by simp [List.getD_eq_getElem?_getD, hd, hj]
  have hb : xF C ^ ((d.set j i).getD j 0) * (vecL (powB C.n) C (colN N C.n j) /
      algebraMap (Polynomial ℚ) (FF C) (CPolynomial.toPoly (1 : PQ))) = colElt C N j i := by
    rw [hdj, CPolynomial.toPoly_one, map_one, div_one]; rfl
  rw [hb] at hid
  have key : ∀ k (hk : k < W.places.length), memInf C SA.1 (W.places.get ⟨k, hk⟩) (ms.getD k 0) (SA.2.getD j []) = true ↔
      ∀ v : IsDedekindDomain.HeightOneSpectrum (OC C.atInf), PlaceIs C.atInf (W.places.get ⟨k, hk⟩) v.asIdeal →
        v.valuation (FF C.atInf) (phiInf C (colElt C N j i)) ≤ WithZero.exp (ms.getD k 0) := by
    intro k hk
    obtain ⟨v₀, ε, hε, -, huniq, hval, -⟩ := fibre_place (biInf C) (mcInf C) hBi W hW ⟨k, hk⟩
    have pc : PlaceCheck C.atInf (biInf C) pX (W.places.get ⟨k, hk⟩) := by
      have := placeCheck_of ((checkFibre_spec hW).1 (W.places.get ⟨k, hk⟩) (List.get_mem _ _)); rwa [hWπ] at this
    haveI : Fact (Irreducible (CPolynomial.toPoly (W.places.get ⟨k, hk⟩).μ)) := ⟨irreducible_of_checkIrrQZ _ _ _ pc.μIrr⟩
    have hμm : (CPolynomial.toPoly (W.places.get ⟨k, hk⟩).μ).Monic := monic_of_checkIrrQZ pc.μIrr
    rw [memInf_iff_ord hμm hε pc _ SA.1 _ _ (coeff_zero_recip _ hQ) hid (hprec k hk)]
    constructor
    · intro h v hv
      rw [(huniq v).1 hv, hval]; exact h
    · intro h
      exact (hval _ _).1 (h v₀ ((huniq v₀).2 rfl))
  unfold memCol
  rw [← hSA, List.all_eq_true]
  constructor
  · intro h k hk v hv
    have hmem : (W.places.get ⟨k, hk⟩, ms.getD k 0) ∈ W.places.zip ms := by
      rw [List.mem_iff_getElem]
      refine ⟨k, by simp [hms, hk], ?_⟩
      simp [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hms ▸ hk : k < ms.length)]
    exact (key k hk).1 (h _ hmem) v hv
  · intro h wm hwm
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 hwm
    have hk' : k < W.places.length := by simp at hk; omega
    rw [← hkeq]
    have e1 : (W.places.zip ms)[k] = (W.places.get ⟨k, hk'⟩, ms.getD k 0) := by
      simp [List.getElem_zip, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hms ▸ hk' : k < ms.length)]
    rw [e1]
    exact (key k hk').2 (h k hk')

end Col

end Risch.AlgC.M3
