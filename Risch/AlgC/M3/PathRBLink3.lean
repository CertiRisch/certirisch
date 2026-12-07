import Risch.AlgC.M3.PathRBNE3
import Risch.AlgC.M2.RB.LinkK

/-!
# ADR 0060 S6b: a checked support over the compositum for `divBCK D` (milestone 2's `LinkK` on K1)

TD-S over `K' = NF P'` needs `divBCK ι D` (`D` on `resDivNFU3'`'s `Kᵢ`-support) as `wdivFun` of a checked
`K'`-support:

* the support (`lk_sK3`): built from the ℚ-support `resDivOf3` exactly as `resDivNFU3'` builds `Kᵢ`'s, at `P'`:
  the finite fibres by `b2_G`, the fibre at infinity by `b2_H`/`sepFK` against `biInf` (its `gcd(n, d)` places);
* `lk_suppFacts3`: it is checked (`suppFacts_b2_inf`, as `suppFacts_resDivNFU3`);
* the cover (`lk_cover3`): a finite `K'`-place over a `Kᵢ`-place in `D`'s support is named by a listed
  witness (`b2_local_w_of`); every place at infinity is listed (`SuppFacts`);
* the multiplicities: index 1 everywhere (`rk_place3`, which covers the places at infinity);
* the degree: `redDiv_deg_of3` over `K'` and over `Kᵢ`, equal by `rk_redDivσ3`.
-/

namespace Risch.AlgC.M3

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField
  IsDedekindDomain

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 inp i).poly)]
  (P' : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P'.poly)]

/-- The `K'`-fibre at infinity, as `resDivNFU3'` builds `Kᵢ`'s. -/
def lk_inf3 : Risch.GC.K.FibreWK (NF P') Unit :=
  ⟨(b2_facs (F2 P') (mapP (Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).inf.π)).headD pXK,
    (b2_H (F2 P').toIrrCert (F2 P') ((Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).inf, (resDivOf3 F2 inp).2.2.inf)
      ((b2_facs (F2 P') (mapP (Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).inf.π)).headD pXK)).map Prod.fst,
    sepFK (F2 P') inp.C.n (MaxCert.bc (mcInf inp.C))
      ((Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).inf, (resDivOf3 F2 inp).2.2.inf)
      ((b2_facs (F2 P') (mapP (Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).inf.π)).headD pXK)⟩

/-- The `K'`-support: `resDivOf3`'s ℚ-support base-changed to `NF P'`, as `resDivNFU3'` does for `Kᵢ`. -/
def lk_sK3 : Risch.GC.K.WSuppK (NF P') Unit :=
  ⟨(b2_G (F2 P').toIrrCert (F2 P') (sepFK (F2 P') inp.C.n (MaxCert.bc (mcPow inp.C)))
      ((Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).fins.zip (resDivOf3 F2 inp).2.2.fin)).map Prod.fst,
    lk_inf3 inp P'⟩

lemma lk_suppFacts3 (hS : S2K inp) [Fact (Irreducible (inp.C.baseChange (NF P')).toPolyK)] :
    Risch.GC.K.SuppFacts (F2 P').toIrrCert (inp.C.baseChange (NF P')) (OrderBasis.bc (powB inp.C.n))
      (MaxCert.bc (mcPow inp.C)) (OrderBasis.bc (biInf inp.C)) (MaxCert.bc (mcInf inp.C))
      (lk_sK3 inp P') := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  haveI : Fact (Irreducible (inp.C.atInf.baseChange (NF P')).toPolyK) := by
    rw [← atInf_baseChange]; infer_instance
  obtain ⟨T, s0, t0, hT, -, hn2, -⟩ := kumSqf_data hS.1
  obtain ⟨T', hT', hsq⟩ := squarefree_of_kumSqf hS.1
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_resDivOf3 F2 hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1) (resDivOf3 F2 inp).2.2 = true := by
    rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf3 F2 inp
  have hlen : (resDivOf3 F2 inp).2.2.inf.length = (Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).inf.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq] at hm'; exact hm'.2
  have hπ : (Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).inf.π = pX := hs.piInf
  have hBK : Risch.GC.K.BasisFacts (inp.C.atInf.baseChange (NF P'))
      (OrderBasis.bc (K := NF P') (biInf inp.C)) (MaxCert.bc (mcInf inp.C)) :=
    cb_basisFacts_transfer inp.C.atInf _ (bcMap _ inp.C.atInf) (bcMap_y _ inp.C.atInf)
      (bcMap_algebraMap _ inp.C.atInf) rfl rfl
      (Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis (checkC01_mcInf3 inp.C hS.1)))
  refine suppFacts_b2_inf Risch.GC.K.irrQZ (F2 P').toIrrCert (F2 P') inp.C
    (checkC01_mcPow3 inp.C hS.1) (checkC01_mcInf3 inp.C hS.1) hT' hsq _ hs _ hm _ (fun z hz πj hπj => ?_)
    _ ?_ ?_
  · have hzs : z.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).fins := (List.of_mem_zip hz).1
    have hlz : z.2.length = z.1.places.length := by
      have hm' := hm
      simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
      exact hm'.1.2 z hz
    exact sepFK_fibre_ok_of (NF.isAlgebraic) Risch.GC.K.irrQZ (F2 P').toIrrCert
      (F2 P') inp.C (checkC01_mcPow3 inp.C hS.1) hT' hsq hs.fin z hlz (hs.fibs _ hzs) πj hπj
  · show Risch.GC.K.checkFibreK _ _ _ (lk_inf3 inp P') = true
    unfold lk_inf3
    rw [hπ, b2_facs_pX, List.headD_cons, atInf_baseChange]
    exact sepFK_fibre_named Risch.GC.K.irrQZ (F2 P').toIrrCert (F2 P') inp.C.atInf (by show 1 ≤ inp.C.n; omega) hs.inf hBK
      ((Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).inf, (resDivOf3 F2 inp).2.2.inf) hlen hs.fibInf pXK
      (by rw [hπ, b2_facs_pX]; simp)
      (b2_sum_pX _ _ _ _ hlen hs.fibInf hπ)
      (fun w _ => by
        rw [show (pXK : Poly (NF P')).natDegree = 1 by
          rw [CPolynomial.natDegree_toPoly, show CPolynomial.toPoly (pXK : Poly (NF P')) = X
            from CPolynomial.X_toPoly, natDegree_X], Nat.mod_one])
  · show (lk_inf3 inp P').π = pXK
    unfold lk_inf3
    rw [hπ, b2_facs_pX]; rfl

/-- **The cover.** A `K'`-place over a `Kᵢ`-place in `D`'s support is named by a witness of `lk_sK`. -/
theorem lk_cover3 (hS : S2K inp) [Fact (Irreducible (inp.C.baseChange (NF (resField3 inp i))).toPolyK)]
    [Fact (Irreducible (inp.C.baseChange (NF P')).toPolyK)] (ι : NF (resField3 inp i) →+* NF P')
    (ιF : FF (inp.C.baseChange (NF (resField3 inp i))) →+* FF (inp.C.baseChange (NF P')))
    (hF : RelMapK ι _ _ ιF) (m₁ : Mults)
    (v' : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange (NF P'))))
    (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resField3 inp i)))) (e : ℕ) (he : 1 ≤ e)
    (hv : ∀ z, Risch.GC.K.Place.val _ (.inl v') (ιF z) = Risch.GC.K.Place.val _ Q z ^ e)
    (hQ : Risch.GC.K.wdivFun _ (resDivNFU3' F2 inp i).2.1 m₁ Q ≠ 0) :
    ∃ fw ∈ (lk_sK3 inp P').fins, ∃ x ∈ fw.places,
      Risch.GC.K.PlaceIs (inp.C.baseChange (NF P')) x v'.asIdeal := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  -- `Q` is finite
  obtain ⟨v, rfl⟩ : ∃ v, Q = .inl v := by
    rcases Q with v | w
    · exact ⟨v, rfl⟩
    · exact (rk_not_inl_inr ιF hF he hv).elim
  -- a witness of `resDivNF`'s support names `v`
  obtain ⟨fw, hfw, x, hx, hxv⟩ : ∃ fw ∈ (resDivNFU3' F2 inp i).2.1.fins, ∃ x ∈ fw.places,
      Risch.GC.K.PlaceIs _ x v.asIdeal := by
    by_contra hno
    push Not at hno
    exact hQ (Risch.GC.K.wdivFun_inl_zero _ v hno)
  rw [resDivNFU3'_fins] at hfw
  obtain ⟨zb, hzb, rfl⟩ := List.mem_map.1 hfw
  obtain ⟨z, hz, hzb'⟩ := List.mem_flatMap.1 hzb
  obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hzb'
  simp only at hx
  obtain ⟨⟨x', mx⟩, hxH, rfl⟩ := List.mem_map.1 hx
  unfold b2_H at hxH
  obtain ⟨pz, hpz, hxH'⟩ := List.mem_flatMap.1 hxH
  obtain ⟨μk, hμk, hμkx⟩ := List.mem_map.1 hxH'
  rw [List.mem_filter, decide_eq_true_eq] at hμk
  obtain ⟨hμkf, hpi⟩ := hμk
  simp only [Prod.mk.injEq] at hμkx
  obtain ⟨rfl, -⟩ := hμkx
  -- the ℚ witness, checked, and the ℚ place it names
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_resDivOf3 F2 hS.1 hS.2))
  have hzf : z.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F2 inp).2.1).fins := (List.of_mem_zip hz).1
  have hfib := hs.fibs _ hzf
  have hpmem : pz.1 ∈ z.1.places := (List.of_mem_zip hpz).1
  have hw := (Risch.GC.K.checkFibre_spec hfib).1 pz.1 hpmem
  obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hpmem
  obtain ⟨P0, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of inp.C (powB inp.C.n) (M1.mcPow inp.C)
    hs.fin z.1 hfib ⟨j, hj⟩
  have hP0 : Risch.GC.K.PlaceIs inp.C pz.1 P0.asIdeal := by
    have := (huniq P0).2 rfl; simpa [hjp] using this
  -- over `Kᵢ`: `v` lies over `P0`
  obtain ⟨T, hT, hsq⟩ := squarefree_of_kumSqf hS.1
  obtain ⟨ha, -, -⟩ := b2_local_w_of NF.isAlgebraic Risch.GC.K.irrQZ (F2 (resField3 inp i)).toIrrCert
    (F2 (resField3 inp i)) inp.C (checkC01_mcPow3 inp.C hS.1) hT hsq z.1.π pz.1 hw P0 hP0
  obtain ⟨Qh, hlQ, hQh⟩ := ha μk hμkf
  have hvQ : v = Qh := HeightOneSpectrum.ext ((hQh _).1 (by rw [← hpi] at hxv; exact hxv))
  subst hvQ
  -- over `K'`: `v'` lies over `P0`, so a base change of the same ℚ witness names it
  have hlo' := rk_trans ιF hF hlQ he hv
  obtain ⟨-, hb, -⟩ := b2_local_w_of NF.isAlgebraic Risch.GC.K.irrQZ (F2 P').toIrrCert (F2 P') inp.C
    (checkC01_mcPow3 inp.C hS.1) hT hsq z.1.π pz.1 hw P0 hP0
  obtain ⟨μk', hμk', hname⟩ := hb v' _ hlo'
  have hpi' := (b2_piOf_facts (F2 P') hw hμk').1
  refine ⟨⟨b2_piOf (F2 P') z.1.π pz.1.α μk',
    (b2_H (F2 P').toIrrCert (F2 P') z (b2_piOf (F2 P') z.1.π pz.1.α μk')).map Prod.fst,
    sepFK (F2 P') inp.C.n (MaxCert.bc (mcPow inp.C)) z (b2_piOf (F2 P') z.1.π pz.1.α μk')⟩, ?_, _, ?_, hname⟩
  · unfold lk_sK3 b2_G
    refine List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, hpi', rfl⟩⟩, rfl⟩
  · refine List.mem_map.2 ⟨(_, pz.2), ?_, rfl⟩
    unfold b2_H
    refine List.mem_flatMap.2 ⟨pz, hpz, List.mem_map.2 ⟨μk', ?_, rfl⟩⟩
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨hμk', rfl⟩

/-- **The link.** `divBCK ι D` is the divisor of a checked `K'`-support, of degree `0`. -/
theorem exists_checkedK'_divBCK3 (hS : S2K inp)
    [Fact (Irreducible (inp.C.baseChange (NF (resField3 inp i))).toPolyK)]
    [Fact (Irreducible (inp.C.baseChange (NF P')).toPolyK)] (ι : NF (resField3 inp i) →+* NF P')
    {p : ℕ} [Fact p.Prime] (σ : NF (resField3 inp i) →+* ℚ_[p]) (σ' : NF P' →+* ℚ_[p])
    (hσ : σ'.comp ι = σ) (m₁ : Mults)
    (hm₁ : Risch.GC.K.checkMults (resDivNFU3' F2 inp i).2.1 m₁ = true)
    (hdeg : degWK (resDivNFU3' F2 inp i).2.1 m₁ = 0)
    (D₁ : Risch.GC.K.Divisor (inp.C.baseChange (NF (resField3 inp i))))
    (hD₁ : ⇑D₁ = Risch.GC.K.wdivFun _ (resDivNFU3' F2 inp i).2.1 m₁) :
    ∃ (B : Risch.GC.OrderBasis (NF P')) (mc : Risch.GC.MaxCert (NF P'))
      (Bi : Risch.GC.OrderBasis (NF P')) (mci : Risch.GC.MaxCert (NF P'))
      (sK : Risch.GC.K.WSuppK (NF P') Unit) (mK : Mults),
      Risch.GC.K.SuppFacts (F2 P').toIrrCert (inp.C.baseChange (NF P')) B mc Bi mci sK ∧
      Risch.GC.K.checkMults sK mK = true ∧ degWK sK mK = 0 ∧
      ⇑(divBCK ι (inp.C.baseChange (NF (resField3 inp i))) (inp.C.baseChange (NF P')) D₁) =
        Risch.GC.K.wdivFun (inp.C.baseChange (NF P')) sK mK := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  obtain ⟨f, hf, hsq⟩ := squarefree_of_kumSqf hS.1
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  obtain ⟨ιF, hx, hy, hc⟩ := exists_bcMapK ι _ _ (rk_hC ι inp.C)
  have hF : RelMapK ι _ _ ιF := ⟨hx, hy, hc⟩
  choose under eu heu hvu using fun Q' => exists_place_overK NF.isAlgebraic ι
    (inp.C.baseChange (NF (resField3 inp i))) (inp.C.baseChange (NF P')) (rk_hC ι inp.C) ιF hx hy hc Q'
  have hlo : ∀ Q', LiesOverK ι _ _ Q' (under Q') (eu Q') := fun Q' => ⟨heu Q', ιF, hF, hvu Q'⟩
  have hone : ∀ Q', eu Q' = 1 := fun Q' =>
    (rk_place3 NF.isAlgebraic NF.isAlgebraic (F2 (resField3 inp i)).toIrrCert (F2 (resField3 inp i))
      (F2 P').toIrrCert (F2 P') ι inp.C hS.1 f hf σ σ' hσ (under Q')).1 Q' (eu Q') (hlo Q')
  have hval : ∀ Q', divBCK ι _ _ D₁ Q' = D₁ (under Q') := fun Q' => by
    rw [divBCK, Finsupp.onFinset_apply, divBCFunK_eq ι _ _ D₁ (hlo Q'), hone Q', Nat.cast_one, one_mul]
  -- the support and its multiplicities
  have hsf := lk_suppFacts3 inp P' hS
  set sK := lk_sK3 inp P' with hsK
  clear_value sK
  let multF : Risch.GC.K.PlaceWK (NF P') Unit → ℤ := fun x =>
    if h : ∃ v' : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange (NF P'))),
      Risch.GC.K.PlaceIs _ x v'.asIdeal then D₁ (under (.inl h.choose)) else 0
  let multI : Risch.GC.K.PlaceWK (NF P') Unit → ℤ := fun x =>
    if h : ∃ w : Risch.GC.K.InfPlace (inp.C.baseChange (NF P')),
      Risch.GC.K.PlaceIs _ x w.1.asIdeal then D₁ (under (.inr h.choose)) else 0
  set mK : Mults := ⟨sK.fins.map fun fw => fw.places.map multF, sK.inf.places.map multI⟩ with hmKdef
  have hmK : Risch.GC.K.checkMults sK mK = true := by
    simp only [Risch.GC.K.checkMults, mK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.length_map, true_and, and_true]
    intro fm hfm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hfm
    simp [List.getElem_zip]
  -- `wdivFun` is `divBCK D` place by place
  have hdiv : ⇑(divBCK ι _ _ D₁) = Risch.GC.K.wdivFun (inp.C.baseChange (NF P')) sK mK := by
    funext Q'
    rw [hval]
    rcases Q' with v' | w'
    · by_cases hnm : ∃ (k : ℕ) (hk : k < sK.fins.length) (j : ℕ) (hj : j < sK.fins[k].places.length),
          Risch.GC.K.PlaceIs _ sK.fins[k].places[j] v'.asIdeal
      · obtain ⟨k, hk, j, hj, hkj⟩ := hnm
        rw [Risch.GC.K.wdivFun_inl_of _ hsf hmK k hk j hj v' hkj]
        have hkm : k < mK.fin.length := by simpa [mK] using hk
        rw [List.getD_eq_getElem _ _ hkm]
        have hjm : j < (mK.fin[k]'hkm).length := by simpa [mK] using hj
        rw [List.getD_eq_getElem _ _ hjm]
        simp only [mK, List.getElem_map, multF]
        have hex : ∃ v'' : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange (NF P'))),
            Risch.GC.K.PlaceIs _ sK.fins[k].places[j] v''.asIdeal := ⟨v', hkj⟩
        rw [dif_pos hex]
        obtain ⟨v0, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of _ _ _ hsf.fin sK.fins[k]
          (hsf.fibs _ (List.getElem_mem hk)) ⟨j, hj⟩
        have e1 : hex.choose = v0 := (huniq _).1 hex.choose_spec
        have e2 : v' = v0 := (huniq _).1 hkj
        rw [e1, ← e2]
      · rw [Risch.GC.K.wdivFun_inl_zero _ v' fun fw hfw x hx hxv => hnm (by
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          exact ⟨k, hk, j, hj, hxv⟩)]
        by_contra h0
        obtain ⟨fw, hfw, x, hx, hxv⟩ := lk_cover3 inp i P' hS ι ιF hF m₁ v' (under (.inl v'))
          (eu (.inl v')) (heu _) (hvu _) (by rw [← congrFun hD₁]; exact h0)
        rw [← hsK] at hfw
        apply hnm
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hfw
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        exact ⟨k, hk, j, hj, hxv⟩
    · obtain ⟨j, hj, hjw⟩ := Risch.GC.K.inf_listed_of _ hsf w'
      rw [Risch.GC.K.wdivFun_inr_of _ hsf hmK j hj w' hjw]
      have hjm : j < mK.inf.length := by simpa [mK] using hj
      rw [List.getD_eq_getElem _ _ hjm]
      simp only [mK, List.getElem_map, multI]
      have hex : ∃ w : Risch.GC.K.InfPlace (inp.C.baseChange (NF P')),
          Risch.GC.K.PlaceIs _ sK.inf.places[j] w.1.asIdeal := ⟨w', hjw⟩
      obtain ⟨w0, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_inf_of (inp.C.baseChange (NF P'))
        (OrderBasis.bc (biInf inp.C)) (MaxCert.bc (mcInf inp.C)) hsf.inf sK.inf hsf.piInf hsf.fibInf ⟨j, hj⟩
      split_ifs with hh
      · have e1 : hh.choose = w0 := (huniq _).1 hh.choose_spec
        have e2 : w' = w0 := (huniq _).1 hjw
        rw [e1, ← e2]
      · exact absurd hex hh
  -- the degree: `deg red` over `K'` and over `Kᵢ` (`redDiv_deg_of`), equal by `rk_redDivσ`
  have hfK' := cb_superF_bc (K := NF P') inp.C hf
  have hfK := cb_superF_bc (K := NF (resField3 inp i)) inp.C hf
  obtain ⟨gwK', hgwK'⟩ := lb_goodW (NF P') gw hgw
  obtain ⟨gwK, hgwK⟩ := lb_goodW (NF (resField3 inp i)) gw hgw
  have hsfK := suppFacts_resDivNFU3 F2 inp i hS (F2 (resField3 inp i)).toIrrCert
  have hdK' := Risch.G5.K.redDiv_deg_of3 σ' _ _ hfK' gwK' hgwK' _ _ _ _ sK mK hsf hmK _
    (fun v => congrFun hdiv v)
  have hdK := Risch.G5.K.redDiv_deg_of3 σ _ _ hfK gwK hgwK _ _ _ _ _ m₁ hsfK hm₁ D₁
    (fun v => congrFun hD₁ v)
  have hkey := rk_redDivσ3 NF.isAlgebraic NF.isAlgebraic (F2 (resField3 inp i)).toIrrCert
    (F2 (resField3 inp i)) (F2 P').toIrrCert (F2 P') ι inp.C hS.1 f hf σ σ' hσ D₁
  refine ⟨_, _, _, _, sK, mK, hsf, hmK, ?_, hdiv⟩
  show degWK sK mK = 0
  rw [degWK, ← hdK', hkey, hdK]
  exact hdeg
end Risch.AlgC.M3
