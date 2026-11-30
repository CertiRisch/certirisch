import Risch.K0.DivToK
import Risch.GC.Div.InfBand

/-!
# Divisors: the G3b statements (ADR 0029, D-S4 and D-S5)

`L_basis` (Hess Thm 5.1 as a certificate) and `L_eq_bot`, assembled from the key lemma's
hypotheses at every listed fibre (`localData_fin`) and at infinity (`localData_inf`).
-/

namespace Risch.GC

open Polynomial CompPoly IsDedekindDomain

section K4

variable {C : Curve} [Fact (Irreducible C.toPolyK)] (B : OrderBasis)

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

end K4

lemma list_sum_flatMap' {α : Type*} (L : List α) (f : α → List ℤ) :
    (L.flatMap f).sum = (L.map fun a => (f a).sum).sum := by
  k0wrap Risch.GC.K.list_sum_flatMap'

/-- A sum over `zip` with every term but the `k`-th zero. -/
lemma sum_zip_single {α β : Type*} (l : List α) (ms : List β) (hlen : ms.length = l.length)
    (F : α × β → ℤ) (k : ℕ) (hk : k < l.length)
    (hz : ∀ t (ht : t < l.length), t ≠ k → F (l[t], ms[t]'(hlen ▸ ht)) = 0) :
    ((l.zip ms).map F).sum = F (l[k], ms[k]'(hlen ▸ hk)) := by
  k0wrap Risch.GC.K.sum_zip_single

section ToK

/-! Debt 21 S2: indexing through the witness conversions. -/

lemma fins_toK_length (s : WSupp) : (Risch.GC.K.WSupp.toK s).fins.length = s.fins.length := by
  simp [Risch.GC.K.WSupp.toK]

lemma places_toK_length (fw : FibreW) : (Risch.GC.K.FibreW.toK fw).places.length = fw.places.length := by
  simp [Risch.GC.K.FibreW.toK]

lemma fin_place_toK (s : WSupp) (k : ℕ) (hk : k < (Risch.GC.K.WSupp.toK s).fins.length) (i : ℕ)
    (hi : i < ((Risch.GC.K.WSupp.toK s).fins[k]'hk).places.length) :
    ((Risch.GC.K.WSupp.toK s).fins[k]'hk).places[i]'hi =
      Risch.GC.K.PlaceW.toK ((s.fins[k]'(by simpa [Risch.GC.K.WSupp.toK] using hk)).places[i]'
        (by simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using hi)) := by
  simp [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK]

lemma inf_place_toK (s : WSupp) (i : ℕ) (hi : i < (Risch.GC.K.WSupp.toK s).inf.places.length) :
    (Risch.GC.K.WSupp.toK s).inf.places[i]'hi =
      Risch.GC.K.PlaceW.toK (s.inf.places[i]'(by simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using hi)) := by
  simp [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK]

lemma fins_pi_toK (fins : List FibreW) : (fins.map Risch.GC.K.FibreW.toK).map (·.π) = fins.map (·.π) := by
  simp only [List.map_map]; rfl

lemma fibs_toK {C : Curve} {B : OrderBasis} {fins : List FibreW} (h : ∀ fw ∈ fins, checkFibre C B fw = true) :
    ∀ fw ∈ fins.map Risch.GC.K.FibreW.toK, Risch.GC.K.checkFibreK Risch.GC.K.irrQZ C B fw = true := by
  intro fw hfw
  obtain ⟨fw0, h0, rfl⟩ := List.mem_map.1 hfw
  rw [← Risch.GC.K.checkFibre_toK]; exact h fw0 h0

lemma notPlaceIs_toK {C : Curve} [Fact (Irreducible C.toPolyK)] {fins : List FibreW} {P : Ideal (OC C)}
    (h : ∀ fw ∈ fins, ∀ w ∈ fw.places, ¬ PlaceIs C w P) :
    ∀ fw ∈ fins.map Risch.GC.K.FibreW.toK, ∀ w ∈ fw.places, ¬ Risch.GC.K.PlaceIs C w P := by
  intro fw hfw w hw
  obtain ⟨fw0, h0, rfl⟩ := List.mem_map.1 hfw
  obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 hw
  rw [Risch.K0.Wrap.placeIs_iff]; exact h fw0 h0 w0 hw0

end ToK

section Listed

variable {D : Curve} [Fact (Irreducible D.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- Two places of one checked fibre never name the same prime. -/
lemma placeIs_inj (hmax : BasisFacts D B mc) (fw : FibreW) (h : checkFibre D B fw = true)
    {i i' : Fin fw.places.length} (hii : i ≠ i') {Q : Ideal (OC D)}
    (h1 : PlaceIs D (fw.places.get i) Q) (h2 : PlaceIs D (fw.places.get i') Q) : False := by
  rw [Risch.GC.K.checkFibre_toK] at h
  have hl := places_toK_length fw
  refine Risch.GC.K.placeIs_inj (Risch.K0.Wrap.basisFacts_toK hmax) _ h (i := Fin.cast hl.symm i)
    (i' := Fin.cast hl.symm i') (Q := Q) (fun e => hii (Fin.cast_injective _ e)) ?_ ?_
  · rw [Risch.K0.Wrap.get_toK]; exact (Risch.K0.Wrap.placeIs_iff D _ Q).2 h1
  · rw [Risch.K0.Wrap.get_toK]; exact (Risch.K0.Wrap.placeIs_iff D _ Q).2 h2

/-- Places of fibres over distinct `π` never name the same prime. -/
lemma placeIs_disjoint {fw fw' : FibreW} (h : checkFibre D B fw = true) (h' : checkFibre D B fw' = true)
    (hne : fw.π ≠ fw'.π) {w w' : PlaceW} (hw : w ∈ fw.places) (hw' : w' ∈ fw'.places)
    {Q : Ideal (OC D)} [hQ : Q.IsPrime] (h1 : PlaceIs D w Q) (h2 : PlaceIs D w' Q) : False := by
  rw [Risch.GC.K.checkFibre_toK] at h h'
  exact Risch.GC.K.placeIs_disjoint h h' hne (List.mem_map_of_mem hw) (List.mem_map_of_mem hw')
    ((Risch.K0.Wrap.placeIs_iff D w Q).2 h1) ((Risch.K0.Wrap.placeIs_iff D w' Q).2 h2)

end Listed

section WDiv

variable (C : Curve) [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis}
  {mci : MaxCert} {s : WSupp} {m : Mults}

lemma checkSupp_spec (hs : checkSupp C B mc Bi mci s = true) :
    checkMax C B mc = true ∧ checkMaxAt C.atInf Bi mci = true ∧ (∀ fw ∈ s.fins, checkFibre C B fw = true) ∧
      checkFibre C.atInf Bi s.inf = true ∧ s.inf.π = pX ∧
      ∀ i j, i < s.fins.length → j < s.fins.length → i ≠ j → (s.fins[i]?.map (·.π)).getD 0 ≠
        (s.fins[j]?.map (·.π)).getD 0 := by
  rw [Risch.GC.K.checkSupp_toK] at hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Risch.GC.K.checkSupp_spec C hs
  refine ⟨h1, h2, fun fw hfw => ?_, ?_, h5, fun i j hi hj hij => ?_⟩
  · rw [Risch.GC.K.checkFibre_toK]; exact h3 _ (List.mem_map_of_mem hfw)
  · rw [Risch.GC.K.checkFibre_toK]; exact h4
  · have := h6 i j (by rwa [fins_toK_length]) (by rwa [fins_toK_length]) hij
    rwa [getD_fins_toK, getD_fins_toK] at this

lemma checkMults_spec (hm : checkMults s m = true) :
    m.fin.length = s.fins.length ∧ (∀ k (hk : k < s.fins.length),
      (m.fin.getD k []).length = s.fins[k].places.length) ∧ m.inf.length = s.inf.places.length := by
  rw [← Risch.GC.K.checkMults_toK] at hm
  obtain ⟨h1, h2, h3⟩ := Risch.GC.K.checkMults_spec hm
  refine ⟨by rwa [fins_toK_length] at h1, fun k hk => ?_,
    by simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using h3⟩
  have := h2 k (by rwa [fins_toK_length])
  simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using this

/-- `wdivFun` at a listed finite place is its multiplicity. -/
lemma wdivFun_inl_of (hs : SuppFacts C B mc Bi mci s) (hm : checkMults s m = true) (k : ℕ)
    (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C s.fins[k].places[i] v.asIdeal) :
    wdivFun C s m (.inl v) = (m.fin.getD k []).getD i 0 := by
  rw [← Risch.GC.K.checkMults_toK] at hm
  have hk' : k < (Risch.GC.K.WSupp.toK s).fins.length := by rwa [fins_toK_length]
  have hi' : i < ((Risch.GC.K.WSupp.toK s).fins[k]'hk').places.length := by
    simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using hi
  have hv' : Risch.GC.K.PlaceIs C (((Risch.GC.K.WSupp.toK s).fins[k]'hk').places[i]'hi') v.asIdeal := by
    rw [fin_place_toK]; exact (Risch.K0.Wrap.placeIs_iff C _ _).2 hv
  rw [← Risch.K0.Wrap.wdivFun_eq]
  exact Risch.GC.K.wdivFun_inl_of C (suppFacts_toK C hs) hm k hk' i hi' v hv'

lemma wdivFun_inl (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true) (k : ℕ)
    (hk : k < s.fins.length) (i : ℕ) (hi : i < s.fins[k].places.length) (v : HeightOneSpectrum (OC C))
    (hv : PlaceIs C s.fins[k].places[i] v.asIdeal) :
    wdivFun C s m (.inl v) = (m.fin.getD k []).getD i 0 := by
  rw [Risch.GC.K.checkSupp_toK] at hs
  exact wdivFun_inl_of C (suppFacts_ofK C (Risch.GC.K.checkSupp_facts C hs)) hm k hk i hi v hv

/-- `wdivFun` at a listed infinite place is its multiplicity. -/
lemma wdivFun_inr_of (hs : SuppFacts C B mc Bi mci s) (hm : checkMults s m = true) (i : ℕ)
    (hi : i < s.inf.places.length) (w : InfPlace C) (hw : PlaceIs C.atInf s.inf.places[i] w.1.asIdeal) :
    wdivFun C s m (.inr w) = m.inf.getD i 0 := by
  rw [← Risch.GC.K.checkMults_toK] at hm
  have hi' : i < (Risch.GC.K.WSupp.toK s).inf.places.length := by
    simpa [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK] using hi
  have hw' : Risch.GC.K.PlaceIs C.atInf ((Risch.GC.K.WSupp.toK s).inf.places[i]'hi') w.1.asIdeal := by
    rw [inf_place_toK]; exact (Risch.K0.Wrap.placeIs_iff C.atInf _ _).2 hw
  rw [← Risch.K0.Wrap.wdivFun_eq]
  exact Risch.GC.K.wdivFun_inr_of C (suppFacts_toK C hs) hm i hi' w hw'

lemma wdivFun_inr (hs : checkSupp C B mc Bi mci s = true) (hm : checkMults s m = true) (i : ℕ)
    (hi : i < s.inf.places.length) (w : InfPlace C) (hw : PlaceIs C.atInf s.inf.places[i] w.1.asIdeal) :
    wdivFun C s m (.inr w) = m.inf.getD i 0 := by
  rw [Risch.GC.K.checkSupp_toK] at hs
  exact wdivFun_inr_of C (suppFacts_ofK C (Risch.GC.K.checkSupp_facts C hs)) hm i hi w hw

/-- At a finite place no listed witness names, `wdivFun` is `0`. -/
lemma wdivFun_inl_zero (v : HeightOneSpectrum (OC C))
    (hv : ∀ fw ∈ s.fins, ∀ w ∈ fw.places, ¬ PlaceIs C w v.asIdeal) : wdivFun C s m (.inl v) = 0 := by
  rw [← Risch.K0.Wrap.wdivFun_eq]
  exact Risch.GC.K.wdivFun_inl_zero C (s := Risch.GC.K.WSupp.toK s) v (notPlaceIs_toK hv)

/-- Every infinite place is named by a witness of the fibre at infinity (S9's completeness). -/
lemma inf_listed_of (hs : SuppFacts C B mc Bi mci s) (w : InfPlace C) :
    ∃ (i : ℕ) (hi : i < s.inf.places.length), PlaceIs C.atInf s.inf.places[i] w.1.asIdeal := by
  obtain ⟨i, hi, hP⟩ := Risch.GC.K.inf_listed_of C (suppFacts_toK C hs) w
  rw [inf_place_toK] at hP
  exact ⟨i, _, (Risch.K0.Wrap.placeIs_iff C.atInf _ _).1 hP⟩

lemma inf_listed (hs : checkSupp C B mc Bi mci s = true) (w : InfPlace C) :
    ∃ (i : ℕ) (hi : i < s.inf.places.length), PlaceIs C.atInf s.inf.places[i] w.1.asIdeal := by
  rw [Risch.GC.K.checkSupp_toK] at hs
  exact inf_listed_of C (suppFacts_ofK C (Risch.GC.K.checkSupp_facts C hs)) w

end WDiv

section Spec

variable (C : Curve) [Fact (Irreducible C.toPolyK)] (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis)
  (mci : MaxCert) (s : WSupp)
  (m : Mults) (lc : LCert)

/-- The `L(D)` check, unpacked. -/
structure LSpec : Prop where
  supp : SuppFacts C B mc Bi mci s
  mults : checkMults s m = true
  dlen : lc.d.length = C.n
  k4 : meq (mmul lc.N lc.S C.n C.n C.n) ((mid C.n).map (·.map
    (piPow (s.fins.map (·.π)) lc.hexp * piPow (s.fins.map (·.π)) lc.dexp * ·))) C.n C.n = true
  k4g : ∀ k (hk : k < s.fins.length) i (hi : i < s.fins[k].places.length),
    (m.fin.getD k []).getD i 0 ≤ ((lc.gexp.getD k 0 * s.fins[k].places[i].e : ℕ) : ℤ)
  fin : ∀ k (hk : k < s.fins.length),
    (s.fins[k].places.zip (m.fin.getD k [])).all (fun wm => (List.range C.n).all fun j =>
      memFin C B (piPow (s.fins.map (·.π)) lc.dexp) wm.1 wm.2 (colN lc.N C.n j)) = true ∧
    leftInv (lc.L.getD k []) (psiFin C B lc.N (piPow (s.fins.map (·.π)) lc.dexp) s.fins[k] (m.fin.getD k [])) = true
  inf2 : (s.inf.places.zip m.inf).all (fun wm =>
      (infCoords C B lc.N (piPow (s.fins.map (·.π)) lc.dexp) lc.d).2.all fun a =>
        memInf C (infCoords C B lc.N (piPow (s.fins.map (·.π)) lc.dexp) lc.d).1 wm.1 wm.2 a) = true
  inf6 : leftInv lc.Linf (psiInf C (infCoords C B lc.N (piPow (s.fins.map (·.π)) lc.dexp) lc.d).1
      (infCoords C B lc.N (piPow (s.fins.map (·.π)) lc.dexp) lc.d).2 s.inf m.inf) = true
  glen : lc.gexp.length = s.fins.length
  Llen : lc.L.length = s.fins.length
  dxlen : lc.dexp.length = s.fins.length
  hxlen : lc.hexp.length = s.fins.length

omit [Fact (Irreducible C.toPolyK)] in
lemma fins_toK (s : WSupp) : (Risch.GC.K.WSupp.toK s).fins = s.fins.map Risch.GC.K.FibreW.toK := rfl

/-- ℚ's `LSpec` gives the generic one at `toK s` (debt 21 S2). -/
lemma lspec_toK (h : LSpec C B mc Bi mci s m lc) :
    Risch.GC.K.LSpec Risch.GC.K.irrQZ C B mc Bi mci (Risch.GC.K.WSupp.toK s) m lc := by
  have hpi : (Risch.GC.K.WSupp.toK s).fins.map (·.π) = s.fins.map (·.π) := by rw [fins_toK, fins_pi_toK]
  refine ⟨suppFacts_toK C h.supp, by rw [Risch.GC.K.checkMults_toK]; exact h.mults, h.dlen, by rw [hpi]; exact h.k4,
    fun k hk i hi => ?_, fun k hk => ?_, ?_, ?_, by rw [fins_toK_length]; exact h.glen,
    by rw [fins_toK_length]; exact h.Llen, by rw [fins_toK_length]; exact h.dxlen,
    by rw [fins_toK_length]; exact h.hxlen⟩
  · rw [fin_place_toK]
    exact h.k4g k _ i _
  · have hk' : k < s.fins.length := by rwa [fins_toK_length] at hk
    obtain ⟨h1, h2⟩ := h.fin k hk'
    have hg : (Risch.GC.K.WSupp.toK s).fins[k]'hk = Risch.GC.K.FibreW.toK (s.fins[k]'hk') := by
      simp [fins_toK]
    rw [hg, hpi, Risch.K0.Wrap.psiFin_toK]
    refine ⟨?_, h2⟩
    simp only [Risch.GC.K.FibreW.toK, List.zip_map_left, List.all_map, Function.comp_def, Prod.map_fst,
      Prod.map_snd, id_eq]
    exact h1
  · rw [hpi]
    simp only [Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK, List.zip_map_left, List.all_map, Function.comp_def,
      Prod.map_fst, Prod.map_snd, id_eq]
    exact h.inf2
  · rw [hpi]
    show leftInv lc.Linf (Risch.GC.K.psiInf C _ _ (Risch.GC.K.FibreW.toK s.inf) m.inf) = true
    rw [Risch.K0.Wrap.psiInf_toK]; exact h.inf6

lemma checkL_spec (h : checkL C B mc Bi mci s m lc = true) : LSpec C B mc Bi mci s m lc := by
  simp only [checkL, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hm⟩, -⟩, -⟩, -⟩, -⟩, hdl⟩, hdxl⟩, hhxl⟩, hgl⟩, hLl⟩, hK4⟩, hK4g⟩, hfin⟩, hinf⟩ := h
  obtain ⟨hl1, hl2, -⟩ := checkMults_spec hm
  refine ⟨checkSupp_facts C hs, hm, hdl, hK4, ?_, ?_, ?_, ?_, hgl, hLl, hdxl, hhxl⟩
  · intro k hk i hi
    simp only [List.all_eq_true, decide_eq_true_eq] at hK4g
    have hmem : ((s.fins[k], m.fin[k]'(by omega)), lc.gexp[k]'(by omega)) ∈ (s.fins.zip m.fin).zip lc.gexp := by
      rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp [List.getElem_zip]⟩
    have := hK4g _ hmem
    have hlk : (m.fin[k]'(by omega)).length = s.fins[k].places.length := by
      have := hl2 k hk; rwa [List.getD_eq_getElem m.fin [] (by omega)] at this
    have hmem2 : (s.fins[k].places[i], (m.fin[k]'(by omega))[i]'(by omega)) ∈
        s.fins[k].places.zip (m.fin[k]'(by omega)) := by
      rw [List.mem_iff_getElem]; exact ⟨i, by simp; omega, by simp [List.getElem_zip]⟩
    have h2 := this _ hmem2
    rw [List.getD_eq_getElem m.fin [] (by omega), List.getD_eq_getElem _ 0 (by omega),
      List.getD_eq_getElem lc.gexp 0 (by omega)]
    exact h2
  · intro k hk
    simp only [List.all_eq_true, Bool.and_eq_true] at hfin
    have hmem : ((s.fins[k], m.fin[k]'(by omega)), lc.L[k]'(by omega)) ∈ (s.fins.zip m.fin).zip lc.L := by
      rw [List.mem_iff_getElem]; exact ⟨k, by simp; omega, by simp [List.getElem_zip]⟩
    obtain ⟨h1, h2⟩ := hfin _ hmem
    rw [List.getD_eq_getElem m.fin [] (by omega), List.getD_eq_getElem lc.L [] (by omega)]
    exact ⟨by simpa [List.all_eq_true] using h1, h2⟩
  · exact hinf.1
  · exact hinf.2

end Spec

section Unlisted

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

/-- **U2.** `δ = Π πᵢ^kᵢ` has valuation `1` at a finite place no witness names. -/
lemma val_piPow_unlisted (hmax : BasisFacts C B mc) (fins : List FibreW)
    (hfib : ∀ fw ∈ fins, checkFibre C B fw = true) (ex : List ℕ) (v : HeightOneSpectrum (OC C))
    (hv : ∀ fw ∈ fins, ∀ w ∈ fw.places, ¬ PlaceIs C w v.asIdeal) :
    Place.val C (.inl v) (algebraMap (Polynomial ℚ) (FF C)
      (CPolynomial.toPoly (piPow (fins.map (·.π)) ex))) = 1 := by
  have := Risch.GC.K.val_piPow_unlisted (Risch.K0.Wrap.basisFacts_toK hmax) _ (fibs_toK hfib) ex v
    (notPlaceIs_toK hv)
  rwa [fins_pi_toK] at this

end Unlisted

section Members

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

lemma fibre_nonempty (hmax : BasisFacts C B mc) {fw : FibreW} (hfw : checkFibre C B fw = true) :
    fw.places ≠ [] := by
  rw [Risch.GC.K.checkFibre_toK] at hfw
  have := Risch.GC.K.fibre_nonempty (Risch.K0.Wrap.basisFacts_toK hmax) hfw
  simpa [Risch.GC.K.FibreW.toK] using this

lemma toPoly_pi_ne_zero (hmax : BasisFacts C B mc) {fw : FibreW} (hfw : checkFibre C B fw = true) :
    CPolynomial.toPoly fw.π ≠ 0 := by
  rw [Risch.GC.K.checkFibre_toK] at hfw
  exact Risch.GC.K.toPoly_pi_ne_zero (Risch.K0.Wrap.basisFacts_toK hmax) hfw

/-- `δ = Π πᵢ^kᵢ ≠ 0`. -/
lemma toPoly_piPow_ne_zero (hmax : BasisFacts C B mc) (fins : List FibreW)
    (hfib : ∀ fw ∈ fins, checkFibre C B fw = true) (ex : List ℕ) :
    CPolynomial.toPoly (piPow (fins.map (·.π)) ex) ≠ 0 := by
  have := Risch.GC.K.toPoly_piPow_ne_zero (Risch.K0.Wrap.basisFacts_toK hmax) _ (fibs_toK hfib) ex
  rwa [fins_pi_toK] at this

lemma xF_eq_algebraMap : xF C = algebraMap (Polynomial ℚ) (FF C) X := by
  exact Risch.GC.K.xF_eq_algebraMap

end Members

section Membership

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis}
  {mci : MaxCert} {s : WSupp} {m : Mults} {lc : LCert}

/-- `π_k^{e_k} ∣ piPow ps ex`. -/
lemma pi_pow_dvd_piPow (fins : List FibreW) (ex : List ℕ) (k : ℕ) (hk : k < fins.length)
    (hex : k < ex.length) :
    CPolynomial.toPoly fins[k].π ^ ex[k] ∣ CPolynomial.toPoly (piPow (fins.map (·.π)) ex) := by
  have := Risch.GC.K.pi_pow_dvd_piPow (fins.map Risch.GC.K.FibreW.toK) ex k (by simpa using hk) hex
  rw [fins_pi_toK] at this
  simpa [Risch.GC.K.FibreW.toK] using this

/-- `piPow` as a `Finset` product. -/
lemma toPoly_piPow (fins : List FibreW) (ex : List ℕ) (hex : ex.length = fins.length) :
    CPolynomial.toPoly (piPow (fins.map (·.π)) ex) = ∏ k : Fin fins.length,
      CPolynomial.toPoly fins[k].π ^ ex.getD k 0 := by
  have := Risch.GC.K.toPoly_piPow (fins.map Risch.GC.K.FibreW.toK) ex (by simpa using hex)
  rw [fins_pi_toK] at this
  rw [this]
  exact Fintype.prod_equiv (finCongr (by simp)) _ _ (fun k => by simp [Risch.GC.K.FibreW.toK])

end Membership

section Indep

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis}
  {mci : MaxCert} {s : WSupp} {m : Mults} {lc : LCert}

end Indep

section Headline

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

/-- D-S4 from the unpacked check (ADR 0054: the closed-form entry point `checkLP` gives `LSpec`
too). -/
theorem L_basis_of (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (lc : LCert) (sp : LSpec C B mc Bi mci s m lc) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span ℚ (Set.range (basisL C B s lc)) ∧
      LinearIndependent ℚ (basisL C B s lc) := by
  obtain ⟨D, hD, hL, hI⟩ := Risch.GC.K.L_basis_of C B mc Bi mci _ m lc (lspec_toK C B mc Bi mci s m lc sp)
  rw [Risch.K0.Wrap.basisL_eq] at hL hI
  exact ⟨D, hD.trans (Risch.K0.Wrap.wdivFun_eq C s m),
    (Risch.K0.Wrap.LSpace_eq C D).symm.trans (hL.trans (Risch.K0.Wrap.span_inst (M := FF C) _ _ _)),
    (Risch.K0.Wrap.li_inst (M := FF C) _ _ _).1 hI⟩

/-- **D-S4 (G3b), the certified basis of `L(D)`** (Hess Thm 5.1): for the divisor `D` the
witnessed divisor denotes, `L(D)` is the `ℚ`-span of `{xⁱ vⱼ : 0 ≤ i ≤ dⱼ}`, which is linearly
independent; so `ℓ(D) = Σⱼ max(0, dⱼ + 1)`. -/
theorem L_basis (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (lc : LCert) (h : checkL C B mc Bi mci s m lc = true) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧
      LSpace C D = Submodule.span ℚ (Set.range (basisL C B s lc)) ∧
      LinearIndependent ℚ (basisL C B s lc) := by
  rw [Risch.GC.K.checkL_toK] at h
  obtain ⟨D, hD, hL, hI⟩ := Risch.GC.K.L_basis Risch.GC.K.irrQZ C B mc Bi mci _ m lc h
  rw [Risch.K0.Wrap.basisL_eq] at hL hI
  exact ⟨D, hD.trans (Risch.K0.Wrap.wdivFun_eq C s m),
    (Risch.K0.Wrap.LSpace_eq C D).symm.trans (hL.trans (Risch.K0.Wrap.span_inst (M := FF C) _ _ _)),
    (Risch.K0.Wrap.li_inst (M := FF C) _ _ _).1 hI⟩

/-- **D-S5 (G3b).** A certificate with every `dⱼ < 0` proves `L(D) = 0` (`d` read through `getD`, as
`basisL` reads it; v2, review M-2). -/
theorem L_eq_bot (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert) (s : WSupp)
    (m : Mults) (lc : LCert) (h : checkL C B mc Bi mci s m lc = true) (hd : ∀ j < C.n, lc.d.getD j 0 < 0) :
    ∃ D : Divisor C, ⇑D = wdivFun C s m ∧ LSpace C D = {0} := by
  rw [Risch.GC.K.checkL_toK] at h
  obtain ⟨D, hD, hL⟩ := Risch.GC.K.L_eq_bot Risch.GC.K.irrQZ C B mc Bi mci _ m lc h hd
  exact ⟨D, hD.trans (Risch.K0.Wrap.wdivFun_eq C s m), (Risch.K0.Wrap.LSpace_eq C D).symm.trans hL⟩

end Headline

end Risch.GC
