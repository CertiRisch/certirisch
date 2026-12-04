import Risch.AlgC.M2.RB.ResDivKSep
import Risch.AlgC.M2.RB.ResDivKSupp

/-!
# ADR 0058 part B, B3: `resDivNF`'s support satisfies `SuppFacts` (M2-S19K, first part)

* `sepFK_fibre_ok`: each `Kᵢ`-fibre of the base-changed support checks with the computed separators
  `sepFK` (part A's `b2_fibre_ok` for the places and the count; the separators by
  `mapSep_mem_iff` across ℚ-places and `polyAt_mem_iff` within one);
* `suppFacts_unit`: `SuppFacts` does not depend on the `Unit` certificate system (every system
  accepts every monic irreducible, `IrrCertSystem.complete`), so M2-S19K's free `S` is harmless;
* `suppFacts_resDivNFU`: the support part of M2-S19K.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField IsDedekindDomain

namespace Risch.AlgC.M2
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

lemma plK_ws (S : IrrCertSystem K W) (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ)
    (πj : Poly K) :
    (b2_H S Fs z πj).map Prod.fst =
      (plK Fs z πj).map fun a => PlaceWK.bcAt S (z.1.places.getD a.1 default) a.2 πj := by
  unfold b2_H plK
  rw [List.map_flatMap, List.map_flatMap]
  conv_lhs => rw [← List.zipIdx_map_fst 0 (z.1.places.zip z.2), List.flatMap_map]
  refine List.flatMap_congr fun pr hpr => ?_
  rw [List.map_map, List.map_map]
  obtain ⟨-, hi, hx⟩ := List.mem_zipIdx hpr
  have hp : z.1.places.getD pr.2 default = pr.1.1 := by
    rw [hx]; simp only [Nat.sub_zero]
    rw [List.getElem_zip, List.getD_eq_getElem]
  refine List.map_congr_left fun μk _ => ?_
  show PlaceWK.bcAt S pr.1.1 μk πj = PlaceWK.bcAt S (z.1.places.getD pr.2 default) μk πj
  rw [hp]

lemma plK_sorted (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (πj : Poly K) :
    ((plK Fs z πj).map Prod.fst).Pairwise (· ≤ ·) := by
  unfold plK
  rw [List.map_flatMap, List.pairwise_flatMap]
  refine ⟨fun pr _ => ?_, ?_⟩
  · rw [List.map_map]
    simp only [Function.comp_def]
    exact List.pairwise_map.2 (List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_of_forall (fun _ _ => trivial)))
  · have h := List.pairwise_lt_range' (s := 0) (n := (z.1.places.zip z.2).length)
    rw [← List.zipIdx_map_snd 0 (z.1.places.zip z.2), List.pairwise_map] at h
    refine h.imp fun {a b} hab x hx y hy => ?_
    simp only [List.map_map, List.mem_map, Function.comp_apply] at hx hy
    obtain ⟨_, -, rfl⟩ := hx
    obtain ⟨_, -, rfl⟩ := hy
    exact hab.le

lemma mem_plK {Fs : FactorSystem K} {z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ} {πj : Poly K}
    {a : ℕ × Poly K} (ha : a ∈ plK Fs z πj) :
    a.1 < z.1.places.length ∧ a.2 ∈ b2_facs Fs (mapP (z.1.places.getD a.1 default).μ) ∧
      b2_piOf Fs z.1.π (z.1.places.getD a.1 default).α a.2 = πj := by
  unfold plK at ha
  obtain ⟨pr, hpr, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨μk, hμk, rfl⟩ := List.mem_map.1 ha
  obtain ⟨hm, hp⟩ := List.mem_filter.1 hμk
  rw [decide_eq_true_eq] at hp
  obtain ⟨-, hi, hx⟩ := List.mem_zipIdx hpr
  simp only [Nat.zero_add, Nat.sub_zero, List.length_zip] at hi hx
  have hg : z.1.places.getD pr.2 default = pr.1.1 := by
    rw [hx, List.getElem_zip, List.getD_eq_getElem]
  refine ⟨by omega, ?_, ?_⟩ <;> simp only [hg] <;> assumption

lemma mem_fibrePairs_of {r i j : ℕ} (hij : i < j) (hj : j < r) : (i, j) ∈ Risch.GC.K.fibrePairs r := by
  simp only [Risch.GC.K.fibrePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl, rfl⟩

lemma getD_mem_of_lt {α : Type*} {l : List α} {d : α} {k : ℕ} (hk : k < l.length) : l.getD k d ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

/-- `sepFK_fibre_ok` from its inputs (generalized in place, ADR 0060 S3). -/
theorem sepFK_fibre_ok_of (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01 : M1.checkC01 C (powB C.n) (M1.mcPow C) = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f)) (hB0 : Risch.GC.K.BasisFacts C (powB C.n) (M1.mcPow C))
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C (powB C.n) z.1 = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP z.1.π)) :
    Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc (powB C.n))
      ⟨πj, (b2_H S Fs z πj).map Prod.fst, sepFK Fs C.n (MaxCert.bc (M1.mcPow C)) z πj⟩ = true := by
  have hn := two_le_n_of_superF hf
  obtain ⟨hπlc, -⟩ := b2_fibre_pi hfw (by omega)
  have hneπ := b2_mapP_ne_zero (K := K) hπlc
  have hBK := cb_basisFacts_powB_of K C hC01
  have hspK := cb_powB_span_of K C hf hsq
  obtain ⟨sep', h'⟩ := b2_fibre_ok_of hK S₀ S Fs C hC01 hf hsq hB0 z.1 z.2 hlen hfw πj hπj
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
  have hchk : ∀ k < pl.length, Risch.GC.K.checkPlaceK S (C.baseChange K) (OrderBasis.bc (powB C.n)) πj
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
  have hsk : (sepFK Fs C.n (MaxCert.bc (M1.mcPow C)) z πj).getD k [] =
      (if (pl.getD i (0, 0)).1 = (pl.getD j (0, 0)).1 then
        polyAtCoords C.n (MaxCert.bc (M1.mcPow C)) (pl.getD i (0, 0)).2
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
    obtain ⟨vA, -, -, -, huA, -⟩ := Risch.GC.K.val_bridge_of C (powB C.n) (M1.mcPow C) hB0 z.1 hfw ⟨A.1, hA1⟩
    obtain ⟨vB, -, -, -, huB, -⟩ := Risch.GC.K.val_bridge_of C (powB C.n) (M1.mcPow C) hB0 z.1 hfw ⟨Bq.1, hB1⟩
    have hPA : Risch.GC.K.PlaceIs C (z.1.places.getD A.1 default) vA.asIdeal := hgA ▸ (huA vA).2 rfl
    have hPB : Risch.GC.K.PlaceIs C (z.1.places.getD Bq.1 default) vB.asIdeal := hgB ▸ (huB vB).2 rfl
    have hwA := hplQ _ (getD_mem_of_lt (d := default) hA1)
    have hwB := hplQ _ (getD_mem_of_lt (d := default) hB1)
    obtain ⟨haA, -, -⟩ := b2_local_w_of hK S₀ S Fs C hC01 hf hsq z.1.π _ hwA vA hPA
    obtain ⟨haB, -, -⟩ := b2_local_w_of hK S₀ S Fs C hC01 hf hsq z.1.π _ hwB vB hPB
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

/-- **A `Kᵢ`-fibre of `resDivNF` checks with the computed separators `sepFK`.** -/
theorem sepFK_fibre_ok (hK : Algebra.IsAlgebraic ℚ K) (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true) (hB0 : Risch.GC.K.BasisFacts C (powB C.n) (M1.mcPow C))
    (z : Risch.GC.K.FibreWK ℚ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ C (powB C.n) z.1 = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs (mapP z.1.π)) :
    Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc (powB C.n))
      ⟨πj, (b2_H S Fs z πj).map Prod.fst, sepFK Fs C.n (MaxCert.bc (M1.mcPow C)) z πj⟩ = true := by
  obtain ⟨f, hf, hsq⟩ := M1.squarefree_of_superM1 h
  exact sepFK_fibre_ok_of hK S₀ S Fs C (M1.checkC01_mcPow C h) hf hsq hB0 z hlen hfw πj hπj

section Unit

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

lemma checkPlaceK_unit_imp (S1 S2 : IrrCertSystem K Unit) {B : OrderBasis K} {π : Poly K}
    {w : Risch.GC.K.PlaceWK K Unit} (h : Risch.GC.K.checkPlaceK S1 C B π w = true) :
    Risch.GC.K.checkPlaceK S2 C B π w = true := by
  have pc := Risch.GC.K.placeCheck_of h
  have e1 : S2.check π w.πIrr = true := S2.complete π pc.πlc (S1.sound _ _ pc.πIrr)
  have e2 : S2.check w.μ w.μIrr = true := S2.complete w.μ pc.μlc (S1.sound _ _ pc.μIrr)
  have h1 : S1.check π w.πIrr = true := pc.πIrr
  have h2 : S1.check w.μ w.μIrr = true := pc.μIrr
  unfold Risch.GC.K.checkPlaceK at h ⊢
  rw [h1, h2] at h
  rw [e1, e2]
  exact h

lemma checkPlaceK_unit (S1 S2 : IrrCertSystem K Unit) (B : OrderBasis K) (π : Poly K)
    (w : Risch.GC.K.PlaceWK K Unit) :
    Risch.GC.K.checkPlaceK S1 C B π w = Risch.GC.K.checkPlaceK S2 C B π w :=
  Bool.eq_iff_iff.2 ⟨checkPlaceK_unit_imp S1 S2, checkPlaceK_unit_imp S2 S1⟩

lemma checkFibreK_unit (S1 S2 : IrrCertSystem K Unit) (B : OrderBasis K) (fw : Risch.GC.K.FibreWK K Unit) :
    Risch.GC.K.checkFibreK S1 C B fw = Risch.GC.K.checkFibreK S2 C B fw := by
  unfold Risch.GC.K.checkFibreK
  simp only [checkPlaceK_unit S1 S2]

/-- **`SuppFacts` does not depend on the `Unit` certificate system.** -/
lemma suppFacts_unit (S1 S2 : IrrCertSystem K Unit) {B : OrderBasis K} {mc : MaxCert K}
    {Bi : OrderBasis K} {mci : MaxCert K} {s : Risch.GC.K.WSuppK K Unit}
    (h : Risch.GC.K.SuppFacts S1 C B mc Bi mci s) : Risch.GC.K.SuppFacts S2 C B mc Bi mci s := by
  haveI : Fact (Irreducible C.atInf.toPolyK) := inferInstance
  refine ⟨h.fin, h.span, h.inf, fun fw hfw => ?_, ?_, h.piInf, h.dist⟩
  · rw [← checkFibreK_unit S1 S2]; exact h.fibs fw hfw
  · rw [← checkFibreK_unit S1 S2]; exact h.fibInf

end Unit

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]

/-- **The support part of M2-S19K.** -/
theorem suppFacts_resDivNFU (hS : S2 inp) (S : IrrCertSystem (NF (resField inp i)) Unit) :
    Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField inp i))) (OrderBasis.bc (powB inp.C.n))
      (MaxCert.bc (mcPow inp.C)) (OrderBasis.bc (biInf inp.C)) (MaxCert.bc (mcInf inp.C))
      (resDivNFU F inp i).2.1 := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP_facts (checkSuppP_resDivOf F hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1) (resDivOf F inp).2.2 = true :=
    by rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf F inp
  refine suppFacts_unit (F (resField inp i)).toIrrCert S ?_
  refine suppFacts_b2 Risch.GC.K.irrQZ (F (resField inp i)).toIrrCert (F (resField inp i)) inp.C hS.1 _ hs _ hm _ fun z hz πj hπj => ?_
  have hzs : z.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins := (List.of_mem_zip hz).1
  have hlen : z.2.length = z.1.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
    exact hm'.1.2 z hz
  exact sepFK_fibre_ok (NF.isAlgebraic) Risch.GC.K.irrQZ (F (resField inp i)).toIrrCert (F (resField inp i)) inp.C hS.1 hs.fin z hlen
    (hs.fibs _ hzs) πj hπj

end Run

end Risch.AlgC.M2
