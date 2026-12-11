import Risch.AlgC.M4.P8.B2P
import Risch.AlgC.M2.RB.ResDivKSuppOk
import Risch.AlgC.M3.ResDivNF3Supp

/-!
# ADR 0062 P8 (§2.29.2 step 2): the base-changed fibres with `sepFK`'s separators pass (class P)

M2's `sepFK_fibre_ok_of` on class P, with `B2P`'s lemmas in place of the Kummer ones.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField IsDedekindDomain
open Risch.AlgC.M4 Risch.AlgC.M4.P6

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-- **`sepFK`'s fibre passes on P** (M2's `sepFK_fibre_ok_of`). -/
theorem sepFK_fibre_ok_P (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap ℚ (AlgebraicClosure ℚ)))))
    (hsmK : SmoothProjP (C.baseChange K).n
      ((C.baseChange K).toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K)))))
    (hn : 2 ≤ C.n) (B : OrderBasis) (mc : MaxCert) (hB0 : Risch.GC.K.BasisFacts C B mc)
    (hBK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C B z.1 = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP z.1.π)) :
    Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc B)
      ⟨πj, (b2_H S Fs z πj).map Prod.fst, sepFK Fs C.n (MaxCert.bc mc) z πj⟩ = true := by
  obtain ⟨hπlc, -⟩ := b2_fibre_pi hfw (by omega)
  have hneπ := b2_mapP_ne_zero (K := K) hπlc
  obtain ⟨sep', h'⟩ := b2_fibre_ok_P hK S₀ S Fs C hsm hsmK hn B mc hB0 hBK hspK z.1 z.2 hlen hfw πj hπj
  have hplQ := (Risch.GC.K.checkFibre_spec hfw).1
  have hspecQ := Risch.GC.K.checkFibre_spec hfw
  set pl := plK Fs z πj with hpl_def
  set ws := (b2_H S Fs z πj).map Prod.fst with hws_def
  have hwsE : ws = pl.map fun a => PlaceWK.bcAt S (z.1.places.getD a.1 default) a.2 πj := plK_ws S Fs z πj
  have hwl : ws.length = pl.length := by rw [hwsE, List.length_map]
  have hwget : ∀ k < pl.length, ws.getD k default =
      PlaceWK.bcAt S (z.1.places.getD (pl.getD k (0, 0)).1 default) (pl.getD k (0, 0)).2 πj := by
    intro k hk
    rw [hwsE, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      List.getD_eq_getElem _ _ hk]
  have hchk : ∀ k < pl.length, Risch.GC.K.checkPlaceK S (C.baseChange K) (OrderBasis.bc B) πj
      (ws.getD k default) = true := fun k hk =>
    (Risch.GC.K.checkFibre_spec h').1 _ (getD_mem_of_lt (show k < ws.length by omega))
  refine Risch.G5.K.checkFibreK_resep hBK hspK (b2_facs_irr Fs hneπ hπj) h' _ ?_
    fun k hk Qi Qj hi hj => ?_
  · simp only [sepFK, List.length_map, ← hpl_def, hwl]
  have hfp : Risch.GC.K.fibrePairs ws.length = Risch.GC.K.fibrePairs pl.length := by rw [hwl]
  have hk' : k < (Risch.GC.K.fibrePairs pl.length).length := by rw [← hfp]; exact hk
  have hab_eq : (Risch.GC.K.fibrePairs ws.length)[k] = (Risch.GC.K.fibrePairs pl.length)[k] :=
    List.getElem_of_eq hfp _
  rw [hab_eq] at hi hj
  obtain ⟨hij, hjl⟩ := Risch.GC.K.mem_fibrePairs (List.getElem_mem hk')
  set i := ((Risch.GC.K.fibrePairs pl.length)[k]).1 with hi_def
  set j := ((Risch.GC.K.fibrePairs pl.length)[k]).2 with hj_def
  have hsk : (sepFK Fs C.n (MaxCert.bc mc) z πj).getD k [] =
      (if (pl.getD i (0, 0)).1 = (pl.getD j (0, 0)).1 then
        polyAtCoords C.n (MaxCert.bc mc) (pl.getD i (0, 0)).2
          ((z.1.places.getD (pl.getD i (0, 0)).1 default).resgen.map mapP)
      else (z.1.sep.getD ((Risch.GC.K.fibrePairs z.1.places.length).idxOf
        ((pl.getD i (0, 0)).1, (pl.getD j (0, 0)).1)) []).map mapP) := by
    unfold sepFK
    rw [List.getD_eq_getElem _ _ (by simpa [← hpl_def] using hk'), List.getElem_map]
  rw [hsk]
  have hxi := hchk i (by omega)
  have hxj := hchk j hjl
  rw [hwget i (by omega)] at hi hxi
  rw [hwget j hjl] at hj hxj
  set A := pl.getD i (0, 0) with hA_def
  set Bq := pl.getD j (0, 0) with hB_def
  by_cases hAB : A.1 = Bq.1
  · rw [if_pos hAB]
    refine ⟨(polyAt_mem_iff hBK hxi hi A.2).2 (AdjoinRoot.mk_self), fun hm => ?_⟩
    rw [show z.1.places.getD Bq.1 default = z.1.places.getD A.1 default by rw [hAB]] at hj hxj
    have h1 := (polyAt_mem_iff hBK hxj hj A.2).1 hm
    have pca := Risch.GC.K.placeCheck_of hxi
    have pcb := Risch.GC.K.placeCheck_of hxj
    have hdvd := AdjoinRoot.mk_eq_zero.1 h1
    have hirrA : Irreducible (CPolynomial.toPoly A.2) := S.sound _ _ pca.μIrr
    have hirrB : Irreducible (CPolynomial.toPoly Bq.2) := S.sound _ _ pcb.μIrr
    have heq : A.2 = Bq.2 := CPolynomial.toPoly_injective (Polynomial.eq_of_monic_of_associated
      (Risch.GC.K.monic_of_lc pca.μlc) (Risch.GC.K.monic_of_lc pcb.μlc)
      (hirrB.associated_of_dvd hirrA hdvd).symm)
    have hgi : ws.get ⟨i, by omega⟩ = PlaceWK.bcAt S (z.1.places.getD A.1 default) A.2 πj := by
      rw [List.get_eq_getElem, ← List.getD_eq_getElem _ default, hwget i (by omega)]
    have hgj : ws.get ⟨j, by omega⟩ = PlaceWK.bcAt S (z.1.places.getD A.1 default) A.2 πj := by
      rw [List.get_eq_getElem, ← List.getD_eq_getElem _ default, hwget j hjl, ← hAB, ← heq]
    exact Risch.GC.K.placeIs_inj hBK ⟨πj, ws, sep'⟩ h' (i := ⟨i, show i < ws.length by omega⟩)
      (i' := ⟨j, show j < ws.length by omega⟩)
      (fun e => by simp [Fin.ext_iff] at e; omega) (hgi ▸ hi) (hgj ▸ hi)
  · rw [if_neg hAB]
    have hle : A.1 ≤ Bq.1 := by
      have hs := plK_sorted Fs z πj
      rw [← hpl_def] at hs
      have := List.pairwise_iff_getElem.1 hs i j
        (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) hij
      rw [hA_def, hB_def, List.getD_eq_getElem _ _ (show i < pl.length by omega),
        List.getD_eq_getElem _ _ hjl]
      simpa using this
    have hlt : A.1 < Bq.1 := lt_of_le_of_ne hle hAB
    obtain ⟨hA1, hA2, hA3⟩ := mem_plK (getD_mem_of_lt (d := (0, 0)) (show i < pl.length by omega))
    obtain ⟨hB1, hB2, hB3⟩ := mem_plK (getD_mem_of_lt (d := (0, 0)) hjl)
    rw [← hA_def] at hA1 hA2 hA3
    rw [← hB_def] at hB1 hB2 hB3
    have hgA : z.1.places.getD A.1 default = z.1.places.get ⟨A.1, hA1⟩ := by
      rw [List.getD_eq_getElem _ _ hA1]; rfl
    have hgB : z.1.places.getD Bq.1 default = z.1.places.get ⟨Bq.1, hB1⟩ := by
      rw [List.getD_eq_getElem _ _ hB1]; rfl
    obtain ⟨vA, -, -, -, huA, -⟩ := Risch.GC.K.val_bridge_of C B mc hB0 z.1 hfw ⟨A.1, hA1⟩
    obtain ⟨vB, -, -, -, huB, -⟩ := Risch.GC.K.val_bridge_of C B mc hB0 z.1 hfw ⟨Bq.1, hB1⟩
    have hPA : Risch.GC.K.PlaceIs C (z.1.places.getD A.1 default) vA.asIdeal := hgA ▸ (huA vA).2 rfl
    have hPB : Risch.GC.K.PlaceIs C (z.1.places.getD Bq.1 default) vB.asIdeal := hgB ▸ (huB vB).2 rfl
    have hwA := hplQ _ (getD_mem_of_lt (d := default) hA1)
    have hwB := hplQ _ (getD_mem_of_lt (d := default) hB1)
    obtain ⟨haA, -, -⟩ := b2_local_w_P hK S₀ S Fs C hsm hsmK B mc hB0 hBK hspK z.1.π _ hwA vA hPA
    obtain ⟨haB, -, -⟩ := b2_local_w_P hK S₀ S Fs C hsm hsmK B mc hB0 hBK hspK z.1.π _ hwB vB hPB
    obtain ⟨QA, hloA, hQA⟩ := haA A.2 hA2
    obtain ⟨QB, hloB, hQB⟩ := haB Bq.2 hB2
    rw [hA3] at hQA
    rw [hB3] at hQB
    rw [(hQA Qi).1 hi, (hQB Qj).1 hj]
    set u := z.1.sep.getD ((Risch.GC.K.fibrePairs z.1.places.length).idxOf (A.1, Bq.1)) [] with hu
    rw [mapSep_mem_iff C hB0 hBK hloA u, mapSep_mem_iff C hB0 hBK hloB u]
    -- the ℚ fibre's reading of its separator for the pair `(A.1, Bq.1)`
    have hmem := mem_fibrePairs_of hlt hB1
    have hidx := List.idxOf_lt_length_of_mem hmem
    set idx := (Risch.GC.K.fibrePairs z.1.places.length).idxOf (A.1, Bq.1) with hidx_def
    have hsl := hspecQ.2.2.1
    have hidx' : idx < z.1.sep.length := by omega
    have hx : ((A.1, Bq.1), u) ∈ (Risch.GC.K.fibrePairs z.1.places.length).zip z.1.sep := by
      have := List.getElem_mem (l := (Risch.GC.K.fibrePairs z.1.places.length).zip z.1.sep)
        (n := idx) (by rw [List.length_zip]; omega)
      rw [List.getElem_zip, List.getElem_idxOf] at this
      rw [hu, List.getD_eq_getElem _ _ hidx']
      exact this
    obtain ⟨⟨⟨-, r1⟩, -⟩, r2⟩ := hspecQ.2.2.2 _ hx
    refine ⟨(Risch.G5.K.mem_iff_reading_of hB0 hwA hPA u).2 r1, fun hm => ?_⟩
    have := (Risch.G5.K.mem_iff_reading_of hB0 hwB hPB u).1 hm
    simp only at r2
    omega

/-- **`SuppFacts` for the base-changed support** (M3's `suppFacts_b2_inf` with the basis facts, span and basis facts
at infinity over `K` as hypotheses). -/
theorem suppFacts_b2_P (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hn : 2 ≤ C.n) (B : OrderBasis) (mc : MaxCert) (Bi : OrderBasis) (mci : MaxCert)
    (hBK : Risch.GC.K.BasisFacts (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc))
    (hspK : (OrderBasis.bc (K := K) B).span (C.baseChange K) =
      (integralClosure (Polynomial K) (FF (C.baseChange K))).toSubmodule)
    (hBKi : Risch.GC.K.BasisFacts (C.baseChange K).atInf (OrderBasis.bc Bi) (MaxCert.bc mci))
    (s' : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s')
    (m : Mults) (hm : Risch.GC.K.checkMults s' m = true)
    (sepF : Risch.GC.K.FibreWK ℚ W₀ × List ℤ → Poly K → List (List (Poly K)))
    (hsepF : ∀ z ∈ s'.fins.zip m.fin, ∀ πj ∈ b2_facs Fs (mapP z.1.π),
      Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc B)
        ⟨πj, (b2_H S Fs z πj).map Prod.fst, sepF z πj⟩ = true)
    (finf : Risch.GC.K.FibreWK K W)
    (hinf : Risch.GC.K.checkFibreK S (C.baseChange K).atInf (OrderBasis.bc Bi) finf = true)
    (hpi : finf.π = pXK) :
    Risch.GC.K.SuppFacts S (C.baseChange K) (OrderBasis.bc B) (MaxCert.bc mc)
      (OrderBasis.bc Bi) (MaxCert.bc mci)
      ⟨(b2_G S Fs sepF (s'.fins.zip m.fin)).map Prod.fst, finf⟩ := by
  classical
  set Z := s'.fins.zip m.fin with hZdef
  have hZfib : ∀ z ∈ Z, z.1 ∈ s'.fins := fun z hz => (List.of_mem_zip hz).1
  have hZchk : ∀ z ∈ Z, Risch.GC.K.checkFibreK S₀ C B z.1 = true := fun z hz =>
    hs.fibs _ (hZfib z hz)
  have hZpi : ∀ z ∈ Z, z.1.π.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly z.1.π) := fun z hz =>
    b2_fibre_pi (hZchk z hz) (by omega)
  refine ⟨hBK, hspK, hBKi, ?_,
      hinf, hpi, ?_⟩
  · intro fw hfw
    simp only [b2_G, List.map_flatMap, List.map_map, List.mem_flatMap, List.mem_map,
      Function.comp_apply] at hfw
    obtain ⟨z, hz, πj, hπ, rfl⟩ := hfw
    exact hsepF z hz πj hπ
  · have hnd : (((b2_G S Fs sepF (s'.fins.zip m.fin)).map Prod.fst).map (·.π)).Nodup := by
      have hmap : ((b2_G S Fs sepF (s'.fins.zip m.fin)).map Prod.fst).map (·.π) = Z.flatMap fun z => b2_facs Fs (mapP z.1.π) := by
        simp [b2_G, List.map_flatMap, List.map_map, Function.comp_def, hZdef]
      rw [hmap, List.nodup_flatMap]
      refine ⟨fun z hz => b2_facs_nodup Fs (b2_mapP_ne_zero (hZpi z hz).1), ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij q hq1 hq2
      have hi' : i < s'.fins.length := by rw [List.length_zip] at hi; omega
      have hj' : j < s'.fins.length := by rw [List.length_zip] at hj; omega
      have e1 : (Z[i]).1 = s'.fins[i] := by simp only [hZdef, List.getElem_zip]
      have e2 : (Z[j]).1 = s'.fins[j] := by simp only [hZdef, List.getElem_zip]
      have hd := hs.dist i j hi' hj' (by omega)
      rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj'] at hd
      simp only [Option.map_some, Option.getD_some] at hd
      obtain ⟨lci, irri⟩ := hZpi _ (List.getElem_mem hi)
      obtain ⟨lcj, irrj⟩ := hZpi _ (List.getElem_mem hj)
      have hcop := b2_coprime_of_ne lci lcj irri irrj (by rw [e1, e2]; exact hd)
      have hcopK := hcop.map (Polynomial.mapRingHom (Rat.castHom K))
      have hd1 := b2_facs_dvd Fs (b2_mapP_ne_zero lci) hq1
      have hd2 := b2_facs_dvd Fs (b2_mapP_ne_zero lcj) hq2
      rw [ebc_toPoly_mapP] at hd1 hd2
      exact (b2_facs_irr Fs (b2_mapP_ne_zero lci) hq1).not_isUnit (hcopK.isUnit_of_dvd' hd1 hd2)
    intro i j hi hj hij heq
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at heq
    simp only [Option.map_some, Option.getD_some] at heq
    have hi2 : i < (((b2_G S Fs sepF (s'.fins.zip m.fin)).map Prod.fst).map (·.π)).length := by simpa using hi
    have hj2 : j < (((b2_G S Fs sepF (s'.fins.zip m.fin)).map Prod.fst).map (·.π)).length := by simpa using hj
    exact hij ((List.Nodup.getElem_inj_iff hnd (hi := hi2) (hj := hj2)).1 (by simpa using heq))

end Risch.AlgC.M4.P8
