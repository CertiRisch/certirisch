import Risch.AlgC.M2.RB.RedEqK
import Risch.AlgC.M2.RB.ResDivKSuppOk
import Risch.AlgC.M2.RB.ResDivKRes
import Risch.AlgC.M2.RB.ResDivKBasic
import Risch.G5.K.RedDeg
import Risch.AlgC.M2.RB.Run2

/-!
# ADR 0058 part B, B5 (for M2-S1, D1): a checked support over the compositum for `divBCK D`

The lead's option 1 (2026-12-01; proof-only, no new signed text). TD-S over `K' = NF P'` needs the
divisor `divBCK ι D` (`D` on `resDivNF`'s `Kᵢ`-support) as `wdivFun` of a checked `K'`-support:

* the support: part A's `b2_sK` at `P'` on M1's ℚ-support (`suppFacts_b2`, `sepFK_fibre_ok`), as
  `resDivNFU` builds `Kᵢ`'s (`lk_sK`, `lk_suppFacts`);
* the cover (`lk_cover`): a `K'`-place over a `Kᵢ`-place in `D`'s support is named by a listed witness
  (the `Kᵢ`-place is named by `bcAt` of a ℚ witness, so lies over its ℚ place; `b2_local_w` at `K'`);
* the multiplicities: each listed witness carries `D` at the `Kᵢ`-place below the place it names
  (`lk_mult`); index 1 (`rk_place`);
* the degree: `redDiv_deg_of` over `K'` and over `Kᵢ`, and `rk_redDivσ`.
-/

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC.M1 Risch.NumField IsDedekindDomain

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
  (P' : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P'.poly)]

/-- The `K'`-support: M1's ℚ-support base-changed to `NF P'` (as `resDivNFU` does for `Kᵢ`). -/
def lk_sK : Risch.GC.K.WSuppK (NF P') Unit :=
  b2_sK (F2 P').toIrrCert (F2 P') (sepFK (F2 P') inp.C.n (MaxCert.bc (mcPow inp.C)))
    (Risch.GC.K.WSupp.toK (resDivOf F2 inp).2.1) (resDivOf F2 inp).2.2

lemma lk_suppFacts (hS : S2 inp) [Fact (Irreducible (inp.C.baseChange (NF P')).toPolyK)] :
    Risch.GC.K.SuppFacts (F2 P').toIrrCert (inp.C.baseChange (NF P')) (OrderBasis.bc (powB inp.C.n))
      (MaxCert.bc (mcPow inp.C)) (OrderBasis.bc (biInf inp.C)) (MaxCert.bc (mcInf inp.C))
      (lk_sK inp P') := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP_facts (checkSuppP_resDivOf F2 hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf F2 inp).2.1) (resDivOf F2 inp).2.2 = true :=
    by rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf F2 inp
  refine suppFacts_b2 Risch.GC.K.irrQZ (F2 P').toIrrCert (F2 P') inp.C hS.1 _ hs _ hm _
    fun z hz πj hπj => ?_
  have hzs : z.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf F2 inp).2.1).fins := (List.of_mem_zip hz).1
  have hlen : z.2.length = z.1.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
    exact hm'.1.2 z hz
  exact sepFK_fibre_ok (NF.isAlgebraic) Risch.GC.K.irrQZ (F2 P').toIrrCert (F2 P') inp.C hS.1 hs.fin z
    hlen (hs.fibs _ hzs) πj hπj

/-- **The cover.** A `K'`-place over a `Kᵢ`-place in `D`'s support is named by a witness of `lk_sK`. -/
theorem lk_cover (hS : S2 inp) [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]
    [Fact (Irreducible (inp.C.baseChange (NF P')).toPolyK)] (ι : NF (resField inp i) →+* NF P')
    (ιF : FF (inp.C.baseChange (NF (resField inp i))) →+* FF (inp.C.baseChange (NF P')))
    (hF : RelMapK ι _ _ ιF) (m₁ : Mults)
    (v' : HeightOneSpectrum (Risch.GC.K.OC (inp.C.baseChange (NF P'))))
    (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resField inp i)))) (e : ℕ) (he : 1 ≤ e)
    (hv : ∀ z, Risch.GC.K.Place.val _ (.inl v') (ιF z) = Risch.GC.K.Place.val _ Q z ^ e)
    (hQ : Risch.GC.K.wdivFun _ (resDivNF F2 Unit inp i).2.1 m₁ Q ≠ 0) :
    ∃ fw ∈ (lk_sK inp P').fins, ∃ x ∈ fw.places,
      Risch.GC.K.PlaceIs (inp.C.baseChange (NF P')) x v'.asIdeal := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  -- `Q` is finite
  obtain ⟨v, rfl⟩ : ∃ v, Q = .inl v := by
    rcases Q with v | w
    · exact ⟨v, rfl⟩
    · exact (rk_not_inl_inr ιF hF he hv).elim
  -- a witness of `resDivNF`'s support names `v`
  obtain ⟨fw, hfw, x, hx, hxv⟩ : ∃ fw ∈ (resDivNF F2 Unit inp i).2.1.fins, ∃ x ∈ fw.places,
      Risch.GC.K.PlaceIs _ x v.asIdeal := by
    by_contra hno
    push Not at hno
    exact hQ (Risch.GC.K.wdivFun_inl_zero _ v hno)
  rw [resDivNF_unit, resDivNFU_fins] at hfw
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
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP_facts (checkSuppP_resDivOf F2 hS.1 hS.2))
  have hzf : z.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf F2 inp).2.1).fins := (List.of_mem_zip hz).1
  have hfib := hs.fibs _ hzf
  have hpmem : pz.1 ∈ z.1.places := (List.of_mem_zip hpz).1
  have hw := (Risch.GC.K.checkFibre_spec hfib).1 pz.1 hpmem
  obtain ⟨j, hj, hjp⟩ := List.getElem_of_mem hpmem
  obtain ⟨P0, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_of inp.C (powB inp.C.n) (M1.mcPow inp.C)
    hs.fin z.1 hfib ⟨j, hj⟩
  have hP0 : Risch.GC.K.PlaceIs inp.C pz.1 P0.asIdeal := by
    have := (huniq P0).2 rfl; simpa [hjp] using this
  -- over `Kᵢ`: `v` lies over `P0`
  obtain ⟨ha, -, -⟩ := b2_local_w NF.isAlgebraic Risch.GC.K.irrQZ (F2 (resField inp i)).toIrrCert
    (F2 (resField inp i)) inp.C hS.1 z.1.π pz.1 hw P0 hP0
  obtain ⟨Qh, hlQ, hQh⟩ := ha μk hμkf
  have hvQ : v = Qh := HeightOneSpectrum.ext ((hQh _).1 (by rw [← hpi] at hxv; exact hxv))
  subst hvQ
  -- over `K'`: `v'` lies over `P0`, so a base change of the same ℚ witness names it
  have hlo' := rk_trans ιF hF hlQ he hv
  obtain ⟨-, hb, -⟩ := b2_local_w NF.isAlgebraic Risch.GC.K.irrQZ (F2 P').toIrrCert (F2 P') inp.C
    hS.1 z.1.π pz.1 hw P0 hP0
  obtain ⟨μk', hμk', hname⟩ := hb v' _ hlo'
  have hpi' := (b2_piOf_facts (F2 P') hw hμk').1
  refine ⟨⟨b2_piOf (F2 P') z.1.π pz.1.α μk',
    (b2_H (F2 P').toIrrCert (F2 P') z (b2_piOf (F2 P') z.1.π pz.1.α μk')).map Prod.fst,
    sepFK (F2 P') inp.C.n (MaxCert.bc (mcPow inp.C)) z (b2_piOf (F2 P') z.1.π pz.1.α μk')⟩, ?_, _, ?_, hname⟩
  · unfold lk_sK b2_sK b2_G
    refine List.mem_map.2 ⟨_, List.mem_flatMap.2 ⟨z, hz, List.mem_map.2 ⟨_, hpi', rfl⟩⟩, rfl⟩
  · refine List.mem_map.2 ⟨(_, pz.2), ?_, rfl⟩
    unfold b2_H
    refine List.mem_flatMap.2 ⟨pz, hpz, List.mem_map.2 ⟨μk', ?_, rfl⟩⟩
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨hμk', rfl⟩

/-- **The link.** `divBCK ι D` is the divisor of a checked `K'`-support, of degree `0`. -/
theorem exists_checkedK'_divBCK (hS : S2 inp)
    [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]
    [Fact (Irreducible (inp.C.baseChange (NF P')).toPolyK)] (ι : NF (resField inp i) →+* NF P')
    {p : ℕ} [Fact p.Prime] (σ : NF (resField inp i) →+* ℚ_[p]) (σ' : NF P' →+* ℚ_[p])
    (hσ : σ'.comp ι = σ) (m₁ : Mults)
    (hm₁ : Risch.GC.K.checkMults (resDivNF F2 Unit inp i).2.1 m₁ = true)
    (hdeg : degWK (resDivNF F2 Unit inp i).2.1 m₁ = 0)
    (D₁ : Risch.GC.K.Divisor (inp.C.baseChange (NF (resField inp i))))
    (hD₁ : ⇑D₁ = Risch.GC.K.wdivFun _ (resDivNF F2 Unit inp i).2.1 m₁) :
    ∃ (B : Risch.GC.OrderBasis (NF P')) (mc : Risch.GC.MaxCert (NF P'))
      (Bi : Risch.GC.OrderBasis (NF P')) (mci : Risch.GC.MaxCert (NF P'))
      (sK : Risch.GC.K.WSuppK (NF P') Unit) (mK : Mults),
      Risch.GC.K.SuppFacts (F2 P').toIrrCert (inp.C.baseChange (NF P')) B mc Bi mci sK ∧
      Risch.GC.K.checkMults sK mK = true ∧ degWK sK mK = 0 ∧
      ⇑(divBCK ι (inp.C.baseChange (NF (resField inp i))) (inp.C.baseChange (NF P')) D₁) =
        Risch.GC.K.wdivFun (inp.C.baseChange (NF P')) sK mK := by
  classical
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  obtain ⟨f, hf, hsq⟩ := squarefree_of_superM1 hS.1
  obtain ⟨-, hgcd, -, -⟩ := superM1_shape hS.1 hf
  obtain ⟨gw, hgw⟩ := lb_goodW_of_squarefree hsq
  obtain ⟨ιF, hx, hy, hc⟩ := exists_bcMapK ι _ _ (rk_hC ι inp.C)
  have hF : RelMapK ι _ _ ιF := ⟨hx, hy, hc⟩
  choose under eu heu hvu using fun Q' => exists_place_overK NF.isAlgebraic ι
    (inp.C.baseChange (NF (resField inp i))) (inp.C.baseChange (NF P')) (rk_hC ι inp.C) ιF hx hy hc Q'
  have hlo : ∀ Q', LiesOverK ι _ _ Q' (under Q') (eu Q') := fun Q' => ⟨heu Q', ιF, hF, hvu Q'⟩
  have hone : ∀ Q', eu Q' = 1 := fun Q' =>
    (rk_place NF.isAlgebraic NF.isAlgebraic (F2 (resField inp i)).toIrrCert (F2 (resField inp i))
      (F2 P').toIrrCert (F2 P') ι inp.C hS.1 f hf σ σ' hσ (under Q')).1 Q' (eu Q') (hlo Q')
  have hval : ∀ Q', divBCK ι _ _ D₁ Q' = D₁ (under Q') := fun Q' => by
    rw [divBCK, Finsupp.onFinset_apply, divBCFunK_eq ι _ _ D₁ (hlo Q'), hone Q', Nat.cast_one, one_mul]
  -- the support and its multiplicities
  set sK := lk_sK inp P' with hsK
  have hsf := lk_suppFacts inp P' hS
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
        obtain ⟨fw, hfw, x, hx, hxv⟩ := lk_cover inp i P' hS ι ιF hF m₁ v' (under (.inl v'))
          (eu (.inl v')) (heu _) (hvu _) (by rw [← congrFun hD₁]; exact h0)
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
      obtain ⟨w0, -, -, -, huniq, -⟩ := Risch.GC.K.val_bridge_inf_of _ _ _ hsf.inf sK.inf hsf.piInf
        hsf.fibInf ⟨j, hj⟩
      split_ifs with hh
      · have e1 : hh.choose = w0 := (huniq _).1 hh.choose_spec
        have e2 : w' = w0 := (huniq _).1 hjw
        rw [e1, ← e2]
      · exact absurd hex hh
  -- the degree: `deg red` over `K'` and over `Kᵢ` (`redDiv_deg_of`), equal by `rk_redDivσ`
  have hfK' := cb_superF_bc (K := NF P') inp.C hf
  have hfK := cb_superF_bc (K := NF (resField inp i)) inp.C hf
  obtain ⟨gwK', hgwK'⟩ := lb_goodW (NF P') gw hgw
  obtain ⟨gwK, hgwK⟩ := lb_goodW (NF (resField inp i)) gw hgw
  have hsfK := suppFacts_resDivNFU F2 inp i hS (F2 (resField inp i)).toIrrCert
  rw [← resDivNF_unit] at hsfK
  have hgcdK : Nat.gcd (inp.C.baseChange (NF (resField inp i))).n
      (mapP (K := NF (resField inp i)) f).natDegree = 1 := by
    rw [Risch.AlgC.M2.natDegree_mapRingHom]; exact hgcd
  have hgcdK' : Nat.gcd (inp.C.baseChange (NF P')).n (mapP (K := NF P') f).natDegree = 1 := by
    rw [Risch.AlgC.M2.natDegree_mapRingHom]; exact hgcd
  have hdK' := Risch.G5.K.redDiv_deg_of σ' _ _ hfK' gwK' hgwK' hgcdK' _ _ _ _ sK mK hsf hmK _
    (fun v => congrFun hdiv v)
  have hdK := Risch.G5.K.redDiv_deg_of σ _ _ hfK gwK hgwK hgcdK _ _ _ _ _ m₁ hsfK hm₁ D₁
    (fun v => congrFun hD₁ v)
  have hkey := rk_redDivσ NF.isAlgebraic NF.isAlgebraic (F2 (resField inp i)).toIrrCert
    (F2 (resField inp i)) (F2 P').toIrrCert (F2 P') ι inp.C hS.1 f hf σ σ' hσ D₁
  refine ⟨_, _, _, _, sK, mK, hsf, hmK, ?_, hdiv⟩
  unfold degWK at hdeg ⊢
  rw [← hdK', hkey, hdK]
  exact hdeg
end Risch.AlgC.M2
