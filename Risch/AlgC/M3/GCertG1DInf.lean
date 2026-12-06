import Risch.AlgC.M3.GCertG1Exit
import Risch.AlgC.M3.P1Bound3
import Risch.AlgC.M3.FibreInf3Proof

/-!
# ADR 0060 stage S5b2: `dInf` at precision `P` agrees with `P₁` (§11ak step 5)

The witnesses of `fibreInfAt3 C P` and `fibreInfAt3 C P′` (`P ≤ P′`) have the same `μ`, `α`, `c`, `e`, and the same
coefficient values up to the shorter precision (`ev_infS3_congr`). So an expansion for the longer witness is one for
the shorter (`isExp_infW3_mono`), and both name the same places (`placeIs_At_mono`). With `ordInf_precR` (exact orders at
`≥ P₁`), `dInf` reads the same `D∞` at `P` as at `P₁` (`dInf_gcert0At_eq`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M3

open CompPoly Risch Risch.GC Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.G5 Polynomial IsDedekindDomain

local notation "tp" => CPolynomial.toPoly

section Mono

variable {μ : PQ} (hμ : (tp μ).Monic)

include hμ in
/-- The coefficients of `infS3` up to the precision do not depend on it (as values in `ℚ(θ)`). -/
lemma ev_infS3_congr (D : InfData3) (B : PQ) {N N' : ℕ} (hNN : N ≤ N') {k : ℕ} (hk : k ≤ N) :
    ev μ (lget (infS3 D N μ B) k) = ev μ (lget (infS3 D N' μ B) k) := by
  unfold infS3
  rw [lget_rootSer_prefix (μ := μ) _ _ _ k (N + 1) (by omega), lget_rootSer_prefix (μ := μ) _ _ _ k (N' + 1) (by omega)]
  refine ev_rootSer_congr hμ _ _ (k + 1) (fun k' hk' => ?_) k
  unfold infG3
  rw [ev_taylorT hμ _ _ _ _ _ (by omega), ev_taylorT hμ _ _ _ _ _ (by omega)]

omit hμ in
lemma infW3_ys' (D : InfData3) (N : ℕ) (B : PQ) (rg : List PQ) :
    (infW3 D N μ B rg).ys = (List.replicate D.r' 0 ++ infS3 D N μ B).take N := rfl

omit hμ in
lemma infW3_z0' (D : InfData3) (N : ℕ) (B : PQ) (rg : List PQ) :
    (infW3 D N μ B rg).z0 = lget (List.replicate D.r' 0 ++ infS3 D N μ B) N := rfl

omit hμ in
lemma infW3_xSeries_eq (D : InfData3) (N : ℕ) (B : PQ) (rg : List PQ) :
    (infW3 D N μ B rg).xSeries = HahnSeries.ofPowerSeries ℤ (Kμ μ)
      (PowerSeries.C (AdjoinRoot.mk (tp μ) (tp 0)) +
        PowerSeries.C (AdjoinRoot.mk (tp μ) (tp (infc3 D μ B))) * PowerSeries.X ^ D.e) := rfl

omit hμ in
lemma infW3_xSeries (D : InfData3) (N N' : ℕ) (B : PQ) (rg : List PQ) :
    (infW3 D N μ B rg).xSeries = (infW3 D N' μ B rg).xSeries :=
  (infW3_xSeries_eq D N B rg).trans (infW3_xSeries_eq D N' B rg).symm

include hμ in
/-- **An expansion for the longer witness is one for the shorter.** -/
lemma isExp_infW3_mono {C : Curve} [Fact (Irreducible C.toPolyK)] (D : InfData3) (B : PQ) (rg : List PQ)
    {N N' : ℕ} (hNN : N ≤ N') {ε : FF C →+* LaurentSeries (Kμ μ)}
    (h : IsExpansion C (infW3 D N' μ B rg) (RingEquiv.refl _) ε) :
    IsExpansion C (infW3 D N μ B rg) (RingEquiv.refl _) ε := by
  set S := fun M => List.replicate D.r' 0 ++ infS3 D M μ B with hSdef
  have hS : ∀ M i, i ≤ M → lget (S M) i = if i < D.r' then 0 else lget (infS3 D M μ B) (i - D.r') := fun M i _ => by
    simp only [S, lget]
    split_ifs with hi
    · rw [List.getD_append _ _ _ _ (by simpa using hi)]; simp [hi]
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]; simp
  have hval : ∀ i ≤ N, AdjoinRoot.mk (tp μ) (tp (lget (S N) i)) = AdjoinRoot.mk (tp μ) (tp (lget (S N') i)) :=
    fun i hi => by
      rw [← ev_apply, ← ev_apply, hS N i hi, hS N' i (by omega)]
      split_ifs
      · rfl
      · exact ev_infS3_congr hμ D B hNN (by omega)
  have htake : ∀ M i, i < M → lget ((S M).take M) i = lget (S M) i := fun M i hi => by
    simp only [lget]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi]
  have hlen : ∀ M, (infW3 D M μ B rg).ys.length = M := fun M => infW3_ys_length D M μ B rg
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [infW3_xSeries D N N' B rg]; exact h1, fun i hi => ?_, ?_⟩
  · rw [hlen] at hi
    have e := h2 i (by rw [hlen]; omega)
    rw [infW3_ys'] at e ⊢
    refine e.trans ?_
    show AdjoinRoot.mk (tp μ) (tp (lget ((S N').take N') i)) = AdjoinRoot.mk (tp μ) (tp (lget ((S N).take N) i))
    rw [htake N' i (by omega), htake N i hi, hval i hi.le]
  · rw [hlen, infW3_z0']
    rcases Nat.lt_or_ge N N' with hlt | hge
    · have e := h2 N (by rw [hlen]; exact hlt)
      rw [infW3_ys'] at e
      refine e.trans ?_
      show AdjoinRoot.mk (tp μ) (tp (lget ((S N').take N') N)) = AdjoinRoot.mk (tp μ) (tp (lget (S N) N))
      rw [htake N' N hlt, hval N le_rfl]
    · have hN : N = N' := le_antisymm hNN hge
      subst hN
      rw [hlen, infW3_z0'] at h3
      exact h3

end Mono

lemma placeIs_Wq_mono {C : Curve} [Fact (Irreducible C.toPolyK)] (D : InfData3) (q : PQ) {N N' : ℕ} (hNN : N ≤ N')
    (hμ : (tp (infWq3 D N' q).μ).Monic) (Q : Ideal (OC C.atInf)) (h : PlaceIs C.atInf (infWq3 D N' q) Q) :
    PlaceIs C.atInf (infWq3 D N q) Q := by
  unfold infWq3 at h hμ ⊢
  split_ifs at h hμ ⊢ with hq
  · obtain ⟨ε, hε, hv⟩ := h
    exact ⟨ε, isExp_infW3_mono (μ := pX) hμ _ _ _ hNN hε, hv⟩
  · obtain ⟨ε, hε, hv⟩ := h
    exact ⟨ε, isExp_infW3_mono (μ := q) hμ _ _ _ hNN hε, hv⟩

/-- **The same places at every precision:** a place named by witness `i` at precision `P′` is named by witness `i` at
`P ≤ P′`. -/
lemma placeIs_At_mono {C : Curve} [Fact (Irreducible C.toPolyK)] (hS : kumSqf C = true) {P P' : ℕ} (hPP : P ≤ P')
    (i : ℕ) (hi : i < (fibreInfAt3 C P).places.length) (hi' : i < (fibreInfAt3 C P').places.length)
    (Q : Ideal (OC C.atInf)) (h : PlaceIs C.atInf (fibreInfAt3 C P').places[i] Q) :
    PlaceIs C.atInf (fibreInfAt3 C P).places[i] Q := by
  have pc : PlaceCheck C.atInf (biInf C) pX (fibreInfAt3 C P').places[i] := by
    have := placeCheck_of ((checkFibre_spec (checkFibre_fibreInfAt3 C hS P')).1 _ (List.getElem_mem hi'))
    exact this
  have hμ := monic_of_checkIrrQZ pc.μIrr
  have hl : i < (infFactors3 (infData3 C)).length := by simpa [fibreInfAt3] using hi
  have e : ∀ M, ∀ (hM : i < (fibreInfAt3 C M).places.length),
      (fibreInfAt3 C M).places[i] = infWq3 (infData3 C) (max (infN3 (infData3 C)) M) ((infFactors3 (infData3 C))[i]) :=
    fun M hM => by simp [fibreInfAt3]
  rw [e P' hi'] at h hμ
  rw [e P hi]
  exact placeIs_Wq_mono _ _ (max_le_max le_rfl hPP) hμ Q h

lemma hermOf_r_len (C : Curve) (g : BElt) : (hermOf C g).r.c.length = C.n := by simp [hermOf]

lemma checkSuppP3_At {C : Curve} (hS : kumSqf C = true) (P : ℕ) : checkSuppP3 C ⟨[], fibreInfAt3 C P⟩ = true := by
  haveI : Fact (Irreducible C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS)⟩
  unfold checkSuppP3
  simp only [Bool.and_eq_true, List.all_nil, List.map_nil, List.length_nil, List.range_zero, beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨hS, checkC01_mcPow3 _ hS⟩, checkC01_mcInf3 _ hS⟩, trivial⟩, checkFibre_fibreInfAt3 C hS P⟩, rfl⟩, trivial⟩

section DInf

variable {C : Curve} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- `ordInf_precR` on the fibre at infinity at precision `M ≥ P₁(r)`. -/
lemma ordInf_At (hS : kumSqf C = true) (r : BElt) (hd0 : tp r.d ≠ 0) (hu0 : vecL (powB C.n) C r.c ≠ 0) {M : ℕ}
    (hM : precR C r ≤ M) (i : ℕ) (hi : i < (fibreInfAt3 C M).places.length) :
    ∃ d : ℤ, ordInf C (powB C.n) r.d (fibreInfAt3 C M).places[i] r.c = some d ∧
      ∀ w : InfPlace C, PlaceIs C.atInf (fibreInfAt3 C M).places[i] w.1 →
        Place.val C (.inr w) (vecL (powB C.n) C r.c / ιA (tp r.d)) = WithZero.exp (-d) := by
  have hs := suppFacts_toK C (checkSuppP3_facts (checkSuppP3_At hS M))
  have hi' : i < (Risch.GC.K.WSupp.toK ⟨[], fibreInfAt3 C M⟩).inf.places.length := by
    simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using hi
  have hN : precR C r ≤ ((Risch.GC.K.WSupp.toK ⟨[], fibreInfAt3 C M⟩).inf.places[i]).ys.length := by
    simp only [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.getElem_map, Risch.GC.K.PlaceW.toK]
    rw [(fibreInfAt3_place (List.getElem_mem hi)).2]; omega
  obtain ⟨d, hd, hv⟩ := ordInf_precR hS hs r hd0 hu0 i hi' hN
  refine ⟨d, ?_, fun w hw => ?_⟩
  · have hoi : ∀ δ w u, Risch.GC.K.ordInf C (powBK C.n) δ (Risch.GC.K.PlaceW.toK w) u = ordInf C (powB C.n) δ w u :=
      fun _ _ _ => rfl
    simp only [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.getElem_map, hoi] at hd
    exact hd
  · have := hv w (by
      simp only [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.getElem_map]
      exact (Risch.K0.Wrap.placeIs_iff C.atInf _ _).2 hw)
    rwa [Risch.K0.Wrap.placeVal_eq] at this

/-- **`dInf` at precision `P` agrees with `P₁`** (§11ak step 5). -/
theorem dInf_At_eq (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] (hS : kumSqf inp.C = true)
    (hd : inp.den ≠ 0) {P₁ P : ℕ} (hP₁ : precR inp.C (hermOf inp.C (gOf inp)).r ≤ P₁) (hP : P₁ ≤ P) :
    ∃ mD, dInf inp.C (gcert0At inp P₁) = some mD ∧ dInf inp.C (gcert0At inp P) = some mD := by
  set r := (hermOf inp.C (gOf inp)).r with hr
  have hd0 : tp r.d ≠ 0 := by
    have := (herm_facts (checkHerm_hermOf3 inp.C hS (gOf inp) hd)).1
    exact fun h => this (CPolynomial.toPoly_injective (h.trans CPolynomial.toPoly_zero.symm))
  have hlow : inp.C.low.length = inp.C.n := by
    obtain ⟨f, hf, -⟩ := squarefree_of_kumSqf hS
    obtain ⟨hV, -, -⟩ := superF_valid hf
    simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hV; exact hV.2
  have hlen : (fibreInfAt3 inp.C P).places.length = (fibreInfAt3 inp.C P₁).places.length := by simp [fibreInfAt3]
  have hz : (fibreInfAt3 inp.C P).places.map (fun _ => (0 : ℤ)) = (fibreInfAt3 inp.C P₁).places.map (fun _ => 0) := by
    simp [List.map_const', hlen]
  by_cases h0 : (r.c.all fun x => x == 0) = true
  · have e : ∀ M, dInf inp.C (gcert0At inp M) =
        some ⟨[], (fibreInfAt3 inp.C M).places.map fun _ => (0 : ℤ)⟩ := fun M => by
      unfold dInf
      rw [if_pos (show ((gcert0At inp M).hw.r.c.all fun x => x == 0) = true from h0)]; rfl
    exact ⟨_, e P₁, (e P).trans (by rw [hz])⟩
  have hu0 : vecL (powB inp.C.n) inp.C r.c ≠ 0 := by
    intro hz0
    apply h0
    rw [List.all_eq_true]
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hx
    have hkn : k < inp.C.n := by rw [← hermOf_r_len inp.C (gOf inp)]; exact hk
    have := coords_zero_of_vecL hlow r.c hz0 k hkn
    rw [lget, List.getD_eq_getElem _ _ hk] at this
    simp [this]
  have hread : ∀ M, P₁ ≤ M → ∀ i (hi : i < (fibreInfAt3 inp.C M).places.length),
      ∃ d, ordInf inp.C (powB inp.C.n) r.d (fibreInfAt3 inp.C M).places[i] r.c = some d ∧
        ∀ w : InfPlace inp.C, PlaceIs inp.C.atInf (fibreInfAt3 inp.C M).places[i] w.1 →
          Place.val inp.C (.inr w) (vecL (powB inp.C.n) inp.C r.c / algebraMap ℚ[X] (FF inp.C) (tp r.d)) =
            WithZero.exp (-d) :=
    fun M hM i hi => ordInf_At hS r hd0 hu0 (by omega) i hi
  set os : ℕ → List (Option ℤ) := fun M => (fibreInfAt3 inp.C M).places.map (fun w =>
    (ordInf inp.C (powB inp.C.n) r.d w r.c).map fun o => max 0 ((w.e : ℤ) - o)) with hos
  have heq : os P = os P₁ := by
    refine List.ext_getElem (by simp [hos, hlen]) fun i hiP hiP₁ => ?_
    simp only [hos, List.length_map] at hiP hiP₁
    simp only [hos, List.getElem_map]
    obtain ⟨d, hd', hv⟩ := hread P hP i hiP
    obtain ⟨d₁, hd₁, hv₁⟩ := hread P₁ le_rfl i hiP₁
    obtain ⟨w, -, -, -, huniq, -⟩ := val_bridge_inf_of inp.C (biInf inp.C) (mcInf inp.C)
      (checkSuppP3_facts (checkSuppP3_At hS P)).inf (fibreInfAt3 inp.C P) rfl
      (checkFibre_fibreInfAt3 inp.C hS P) ⟨i, hiP⟩
    have hw : PlaceIs inp.C.atInf (fibreInfAt3 inp.C P).places[i] w.1 := (huniq w).2 rfl
    have hw₁ := placeIs_At_mono hS hP i hiP₁ hiP _ hw
    have hdd : d = d₁ := by
      have := (hv w hw).symm.trans (hv₁ w hw₁)
      simpa using this
    rw [hd', hd₁, hdd, (fibreInfAt3_place (List.getElem_mem hiP)).1,
      (fibreInfAt3_place (List.getElem_mem hiP₁)).1]
  have hsome : (os P₁).all Option.isSome = true := by
    rw [List.all_eq_true]
    intro o ho
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ho
    simp only [hos, List.length_map] at hi
    obtain ⟨d, hd', -⟩ := hread P₁ le_rfl i hi
    simp [hos, hd']
  have e1 : dInf inp.C (gcert0At inp P₁) = some ⟨[], (os P₁).map (·.getD 0)⟩ := by
    unfold dInf
    rw [if_neg (show ¬ ((gcert0At inp P₁).hw.r.c.all fun x => x == 0) = true from h0),
      if_pos (show ((gcert0At inp P₁).s.inf.places.map fun w => (ordInf inp.C (gcert0At inp P₁).B
        (gcert0At inp P₁).hw.r.d w (gcert0At inp P₁).hw.r.c).map fun o => max 0 ((w.e : ℤ) - o)).all Option.isSome
          = true from hsome)]; rfl
  have e2 : dInf inp.C (gcert0At inp P) = some ⟨[], (os P₁).map (·.getD 0)⟩ := by
    unfold dInf
    have h' : (os P).all Option.isSome = true := heq ▸ hsome
    rw [if_neg (show ¬ ((gcert0At inp P).hw.r.c.all fun x => x == 0) = true from h0),
      if_pos (show ((gcert0At inp P).s.inf.places.map fun w => (ordInf inp.C (gcert0At inp P).B
        (gcert0At inp P).hw.r.d w (gcert0At inp P).hw.r.c).map fun o => max 0 ((w.e : ℤ) - o)).all Option.isSome
          = true from h')]
    show some (⟨[], (os P).map (·.getD 0)⟩ : Mults) = _
    rw [heq]
  exact ⟨_, e1, e2⟩

end DInf

end Risch.AlgC.M3
