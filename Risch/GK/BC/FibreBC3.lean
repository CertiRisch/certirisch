import Risch.GK.BC.FacsX
/-!
# ADR 0060 stage S3: part A's base change of a checked ℚ-fibre, with `sepFK`'s separators (general)

**General (carries to class P).** For any ℚ-curve `D` with a basis `B` (`BasisFacts` over ℚ and, base
changed, over `K`), a checked ℚ-fibre `z` and a `K`-factor `πj` of its `π`: the `K`-fibre of part A's
base-changed witnesses with the separators `sepFK` checks, given its sum condition. No span and no points:
each witness's place is the one `lb_exists_place_bc` constructs (with `LiesOver` the ℚ place), and the
separators are read there (`checkFibreK_of_named`; `mapSep_mem_iff` across ℚ-places, `polyAt_mem_iff`
within one, distinct factors by `plK`'s nodup). Used at infinity on K1 (`D = C.atInf`, `B = biInf`).
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.AlgC IsDedekindDomain
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)

namespace Risch.GK.BC
lemma mem_fibrePairs_of' {r i j : ℕ} (hij : i < j) (hj : j < r) : (i, j) ∈ Risch.GC.K.fibrePairs r := by
  simp only [Risch.GC.K.fibrePairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl, rfl⟩

lemma getD_mem_of_lt' {α : Type*} {l : List α} {d : α} {k : ℕ} (hk : k < l.length) : l.getD k d ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

lemma plK_nodup (Fs : FactorSystem K) (z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ) (πj : Poly K)
    (hnd : ∀ p ∈ z.1.places.zip z.2, (b2_facs Fs ((CM.pm φ) p.1.μ)).Nodup) : (plK φ Fs z πj).Nodup := by
  unfold plK
  rw [List.nodup_flatMap]
  refine ⟨fun pr hpr => ?_, ?_⟩
  · refine List.Nodup.map (fun a b h => (Prod.ext_iff.1 h).2) (List.Nodup.filter _ (hnd _ ?_))
    exact List.fst_mem_of_mem_zipIdx hpr
  · have h1 : (((z.1.places.zip z.2).zipIdx).map Prod.snd).Nodup := by
      rw [List.zipIdx_map_snd]; exact List.nodup_range' 1
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at h1
    refine h1.imp fun {a b} hab => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hxa hxb
    obtain ⟨μ1, -, rfl⟩ := List.mem_map.1 hxa
    obtain ⟨μ2, -, h2⟩ := List.mem_map.1 hxb
    exact hab (Prod.ext_iff.1 h2).1.symm

theorem sepFK_fibre_named (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W)
    (Fs : FactorSystem K) (D : Curve K₀) [Fact (Irreducible D.toPolyK)]
    [Fact (Irreducible (CM.mapC φ (D)).toPolyK)] (hn : 1 ≤ D.n)
    {B : OrderBasis K₀} {mc : MaxCert K₀} (hB0 : Risch.GC.K.BasisFacts D B mc)
    (hBK : Risch.GC.K.BasisFacts (CM.mapC φ (D)) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (z : Risch.GC.K.FibreWK K₀ W₀ × List ℤ) (hlen : z.2.length = z.1.places.length)
    (hfw : Risch.GC.K.checkFibreK S₀ D B z.1 = true)
    (πj : Poly K) (hπj : πj ∈ b2_facs Fs ((CM.pm φ) z.1.π))
    (hsum : (((b2_H φ S Fs z πj).map Prod.fst).map fun w => w.e * (w.μ.natDegree / πj.natDegree)).sum = D.n)
    (hdvdμ : ∀ w ∈ (b2_H φ S Fs z πj).map Prod.fst, w.μ.natDegree % πj.natDegree = 0) :
    Risch.GC.K.checkFibreK S (CM.mapC φ (D)) ((CM.mapB φ) B)
      ⟨πj, (b2_H φ S Fs z πj).map Prod.fst, sepFK φ Fs D.n ((CM.mapMC φ) mc) z πj⟩ = true := by
  classical
  obtain ⟨hπlc, -⟩ := b2_fibre_pi hfw hn
  have hneπ := b2_mapP_ne_zero φ hπlc
  have hplQ := (Risch.GC.K.checkFibre_spec hfw).1
  have hspecQ := Risch.GC.K.checkFibre_spec hfw
  set pl := plK φ Fs z πj with hpl_def
  set ws := (b2_H φ S Fs z πj).map Prod.fst with hws_def
  have hwsE : ws = pl.map fun a => (PlaceWK.bcAt φ) S (z.1.places.getD a.1 default) a.2 πj := plK_ws φ S Fs z πj
  have hwl : ws.length = pl.length := by rw [hwsE, List.length_map]
  have hwget : ∀ k < pl.length, ws.getD k default =
      (PlaceWK.bcAt φ) S (z.1.places.getD (pl.getD k (0, 0)).1 default) (pl.getD k (0, 0)).2 πj := by
    intro k hk
    rw [hwsE, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      List.getD_eq_getElem _ _ hk]
  have hnd : pl.Nodup := plK_nodup φ Fs z πj fun p hp => b2_facs_nodup Fs
    (b2_mapP_ne_zero φ (Risch.GC.K.placeCheck_of (hplQ _ (List.of_mem_zip hp).1)).μlc)
  -- each listed witness: its checks, its ℚ place, and its `K` place lying over it
  have hdata : ∀ k (hk : k < pl.length),
      Risch.GC.K.checkPlaceK S (CM.mapC φ (D)) ((CM.mapB φ) B) πj (ws.getD k default) = true ∧
      ∃ P : HeightOneSpectrum (Risch.GC.K.OC D), ∃ Qh : HeightOneSpectrum (Risch.GC.K.OC (CM.mapC φ (D))),
        Risch.GC.K.PlaceIs D (z.1.places.getD (pl.getD k (0, 0)).1 default) P.asIdeal ∧
        Risch.GC.K.PlaceIs (CM.mapC φ (D)) (ws.getD k default) Qh.asIdeal ∧
        LiesOver D φ (.inl Qh) (.inl P) 1 := by
    intro k hk
    obtain ⟨hA1, hA2, hA3⟩ := mem_plK φ (getD_mem_of_lt' (d := (0, 0)) hk)
    have hwA := hplQ _ (getD_mem_of_lt' (d := default) hA1)
    have pc := Risch.GC.K.placeCheck_of hwA
    have hne := b2_mapP_ne_zero φ pc.μlc
    have hf2 := b2_piOf_facts φ Fs hwA hA2
    rw [hA3] at hf2
    have hchkk := checkPlaceK_bcAt φ S₀ S D B z.1.π _ hwA _ πj (b2_facs_lc Fs hne hA2)
      (b2_facs_irr Fs hne hA2) (b2_facs_dvd Fs hne hA2) (b2_facs_lc Fs hneπ hπj)
      (b2_facs_irr Fs hneπ hπj) hf2.2
    refine ⟨by rw [hwget k hk]; exact hchkk, ?_⟩
    have hgA : z.1.places.getD (pl.getD k (0, 0)).1 default = z.1.places.get ⟨_, hA1⟩ := by
      rw [List.getD_eq_getElem _ _ hA1]; rfl
    obtain ⟨vA, -, -, -, huA, -⟩ := Risch.GC.K.val_bridge_of D B mc hB0 z.1 hfw ⟨_, hA1⟩
    have hPA : Risch.GC.K.PlaceIs D (z.1.places.getD (pl.getD k (0, 0)).1 default) vA.asIdeal :=
      hgA ▸ (huA vA).2 rfl
    obtain ⟨Q, hQ, hlo⟩ := lb_exists_place_bc φ S₀ S D B mc hBK z.1.π _ hwA vA hPA _ πj
      (b2_facs_lc Fs hne hA2) (b2_facs_irr Fs hne hA2) (b2_facs_dvd Fs hne hA2) (b2_facs_lc Fs hneπ hπj)
      (b2_facs_irr Fs hneπ hπj) hf2.2
    exact ⟨vA, Q, hPA, by rw [hwget k hk]; exact hQ, hlo⟩
  have hchk : ∀ k < pl.length, Risch.GC.K.checkPlaceK S (CM.mapC φ (D)) ((CM.mapB φ) B) πj
      (ws.getD k default) = true := fun k hk => (hdata k hk).1
  choose Pf Qf hQf using fun k (hk : k < pl.length) => (hdata k hk).2
  set Q : ℕ → Ideal (Risch.GC.K.OC (CM.mapC φ (D))) := fun k =>
    if hk : k < pl.length then (Qf k hk).asIdeal else ⊥ with hQdef
  refine Risch.G5.K.checkFibreK_of_named hBK πj ws (fun w hw => ?_) hsum hdvdμ Q (fun k hk => ?_) _ ?_
    fun k hk => ?_
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rw [← List.getD_eq_getElem _ default]; exact hchk k (by omega)
  · simp only [hQdef]; rw [dif_pos (by omega)]; exact (hQf k (by omega)).2.1
  · simp only [sepFK, List.length_map, ← hpl_def, hwl]
  have hfp : Risch.GC.K.fibrePairs ws.length = Risch.GC.K.fibrePairs pl.length := by rw [hwl]
  have hk' : k < (Risch.GC.K.fibrePairs pl.length).length := by rw [← hfp]; exact hk
  have hab_eq : (Risch.GC.K.fibrePairs ws.length)[k] = (Risch.GC.K.fibrePairs pl.length)[k] :=
    List.getElem_of_eq hfp _
  rw [hab_eq]
  obtain ⟨hij, hjl⟩ := Risch.GC.K.mem_fibrePairs (List.getElem_mem hk')
  have hi : Risch.GC.K.PlaceIs (CM.mapC φ (D)) (ws.getD ((Risch.GC.K.fibrePairs pl.length)[k]).1 default)
      (Q ((Risch.GC.K.fibrePairs pl.length)[k]).1) := by
    simp only [hQdef]; rw [dif_pos (by omega)]; exact (hQf _ (by omega)).2.1
  have hj : Risch.GC.K.PlaceIs (CM.mapC φ (D)) (ws.getD ((Risch.GC.K.fibrePairs pl.length)[k]).2 default)
      (Q ((Risch.GC.K.fibrePairs pl.length)[k]).2) := by
    simp only [hQdef]; rw [dif_pos hjl]; exact (hQf _ hjl).2.1
  set Qi := Q ((Risch.GC.K.fibrePairs pl.length)[k]).1
  set Qj := Q ((Risch.GC.K.fibrePairs pl.length)[k]).2
  set i := ((Risch.GC.K.fibrePairs pl.length)[k]).1 with hi_def
  set j := ((Risch.GC.K.fibrePairs pl.length)[k]).2 with hj_def
  have hsk : (sepFK φ Fs D.n ((CM.mapMC φ) mc) z πj).getD k [] =
      (if (pl.getD i (0, 0)).1 = (pl.getD j (0, 0)).1 then
        polyAtCoords D.n ((CM.mapMC φ) mc) (pl.getD i (0, 0)).2
          ((z.1.places.getD (pl.getD i (0, 0)).1 default).resgen.map (CM.pm φ))
      else (z.1.sep.getD ((Risch.GC.K.fibrePairs z.1.places.length).idxOf
        ((pl.getD i (0, 0)).1, (pl.getD j (0, 0)).1)) []).map (CM.pm φ)) := by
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
    have hij' : pl.getD i (0, 0) = pl.getD j (0, 0) := Prod.ext hAB heq
    rw [List.getD_eq_getElem _ _ (show i < pl.length by omega), List.getD_eq_getElem _ _ hjl] at hij'
    exact absurd ((List.Nodup.getElem_inj_iff hnd).1 hij') (by omega)
  · rw [if_neg hAB]
    have hle : A.1 ≤ Bq.1 := by
      have hs := plK_sorted φ Fs z πj
      rw [← hpl_def] at hs
      have := List.pairwise_iff_getElem.1 hs i j
        (by rw [List.length_map]; omega) (by rw [List.length_map]; omega) hij
      rw [hA_def, hB_def, List.getD_eq_getElem _ _ (show i < pl.length by omega),
        List.getD_eq_getElem _ _ hjl]
      simpa using this
    have hlt : A.1 < Bq.1 := lt_of_le_of_ne hle hAB
    obtain ⟨hA1, hA2, hA3⟩ := mem_plK φ (getD_mem_of_lt' (d := (0, 0)) (show i < pl.length by omega))
    obtain ⟨hB1, hB2, hB3⟩ := mem_plK φ (getD_mem_of_lt' (d := (0, 0)) hjl)
    rw [← hA_def] at hA1 hA2 hA3
    rw [← hB_def] at hB1 hB2 hB3
    have hgA : z.1.places.getD A.1 default = z.1.places.get ⟨A.1, hA1⟩ := by
      rw [List.getD_eq_getElem _ _ hA1]; rfl
    have hgB : z.1.places.getD Bq.1 default = z.1.places.get ⟨Bq.1, hB1⟩ := by
      rw [List.getD_eq_getElem _ _ hB1]; rfl
    obtain ⟨hPA, hiQ, hloA⟩ := hQf i (show i < pl.length by omega)
    obtain ⟨hPB, hjQ, hloB⟩ := hQf j hjl
    have hwA := hplQ _ (getD_mem_of_lt' (d := default) hA1)
    have hwB := hplQ _ (getD_mem_of_lt' (d := default) hB1)
    have hQi : Qi = (Qf i (show i < pl.length by omega)).asIdeal := by
      simp only [Qi, hQdef]; rw [dif_pos (show i < pl.length by omega)]
    have hQj : Qj = (Qf j hjl).asIdeal := by simp only [Qj, hQdef]; rw [dif_pos hjl]
    rw [hQi, hQj]
    set u := z.1.sep.getD ((Risch.GC.K.fibrePairs z.1.places.length).idxOf (A.1, Bq.1)) [] with hu
    rw [mapSep_mem_iff φ D hB0 hBK hloA u, mapSep_mem_iff φ D hB0 hBK hloB u]
    -- the ℚ fibre's reading of its separator for the pair `(A.1, Bq.1)`
    have hmem := mem_fibrePairs_of' hlt hB1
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

end Risch.GK.BC
