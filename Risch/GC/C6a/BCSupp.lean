import Risch.GC.C6a.BCBridge
import Risch.GC.C6a.B2Gen

/-!
# ADR 0065 C6a-3 (d), (e): `bcSupp`'s `SuppFacts` and coverage, given the local facts (§27.9; draft `4f4df082…`)

`suppFacts_bcSupp_of` and `listed_bcSupp_of`: the signed `suppFacts_bcSupp` (C6a-3-S6) and `listed_bcSupp`
(C6a-3-S7) with `CompleteBC` / `DistinctBC` as extra hypotheses. The signed statements follow once
`place_complete_C` / `place_distinct_C` supply them (with `hsp` from `span_eq_integralClosure`).
P8's `suppFacts_supportPK` over any checked ℚ-support `s`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false

open Polynomial CompPoly Risch.GC Risch.AlgC Risch.AlgC.M2 Risch.AlgC.M4 Risch.AlgC.M4.P6 Risch.AlgC.M4.P8
open IsDedekindDomain Risch.NumField

namespace Risch.GC.C6a

variable {W₀ : Type} [Inhabited W₀]

/-- **C6a-3-S6 given the local facts.** `SuppFacts` over `NF P` for any ℚ-support with `SuppFacts`, given the ℚ
checks of its own bases and `CompleteBC` / `DistinctBC`. -/
theorem suppFacts_bcSupp_of (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (hn : 2 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s)
    (hc : CompleteBC S₀ (F P).toIrrCert C B) (hd : DistinctBC S₀ (F P).toIrrCert C B) :
    Risch.GC.K.SuppFacts (F P).toIrrCert (C.baseChange (NF P)) (OrderBasis.bc B) (MaxCert.bc mc)
      (OrderBasis.bc Bi) (MaxCert.bc mci) (bcSupp F P C mc mci s) := by
  classical
  have : Fact (Irreducible C.atInf.toPolyK) := inferInstance
  have : Fact (Irreducible (C.atInf.baseChange (NF P)).toPolyK) := by
    rw [← atInf_baseChange]; infer_instance
  have hm := checkMults_zeroOnK s
  obtain ⟨hBK, hBKi⟩ := basisFacts_bcC (K := NF P) C hB hBi
  have hspK := span_bcC (K := NF P) C hB
  have hlenOf : ∀ z ∈ s.fins.zip (zeroOnK s).fin, z.2.length = z.1.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
    exact fun z hz => hm'.1.2 z hz
  have hleni : (zeroOnK s).inf.length = s.inf.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq] at hm'
    exact hm'.2
  have hπ : s.inf.π = pX := hs.piInf
  unfold bcSupp
  dsimp only
  refine suppFacts_b2_P S₀ (F P).toIrrCert (F P) C hn B mc Bi mci hBK hspK hBKi s hs (zeroOnK s) hm _
    (fun z hz πj hπj => ?_) _ ?_ ?_
  · exact sepFK_fibre_ok_gen NF.isAlgebraic S₀ (F P).toIrrCert (F P) C hn B mc hs.fin hBK hc hd hspK z
      (hlenOf z hz) (hs.fibs _ (List.of_mem_zip hz).1) πj hπj
  · have hBKi' : Risch.GC.K.BasisFacts (C.atInf.baseChange (NF P))
        (OrderBasis.bc (K := NF P) Bi) (MaxCert.bc mci) :=
      cb_basisFacts_transfer C.atInf _ (bcMap _ C.atInf) (bcMap_y _ C.atInf)
        (bcMap_algebraMap _ C.atInf) rfl rfl hs.inf
    rw [hπ, b2_facs_pX, List.headD_cons, atInf_baseChange]
    exact sepFK_fibre_named S₀ (F P).toIrrCert (F P) C.atInf (by show 1 ≤ C.n; omega) hs.inf hBKi'
      (s.inf, (zeroOnK s).inf) hleni hs.fibInf pXK (by rw [hπ, b2_facs_pX]; simp)
      (b2_sum_pX _ _ _ _ hleni hs.fibInf hπ)
      (fun w _ => by
        rw [show (pXK : Poly (NF P)).natDegree = 1 by
          rw [CPolynomial.natDegree_toPoly, show CPolynomial.toPoly (pXK : Poly (NF P)) = X
            from CPolynomial.X_toPoly, natDegree_X], Nat.mod_one])
  · rw [hπ, b2_facs_pX]; rfl

/-- **C6a-3-S7 given the local facts.** Coverage over `NF P`: if every finite place of `C` containing `g` is named in
`s`, then every finite place of `C_K` containing `g` is named in `bcSupp s`. -/
theorem listed_bcSupp_of (F : FactorDeliverable) (P : CompPoly.Extension.ExtensionParams ℚ)
    [Fact (Irreducible P.poly)] (S₀ : IrrCertSystem ℚ W₀) (C : Curve) [Fact (Irreducible C.toPolyK)]
    [Fact (Irreducible (C.baseChange (NF P)).toPolyK)] (hn : 2 ≤ C.n) {B Bi : OrderBasis} {mc mci : MaxCert}
    (hB : checkMax C B mc = true) (hBi : checkMaxAt C.atInf Bi mci = true)
    (s : Risch.GC.K.WSuppK ℚ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s)
    (hc : CompleteBC S₀ (F P).toIrrCert C B) (hd : DistinctBC S₀ (F P).toIrrCert C B) (g : PQ)
    (hcov : ∀ v : HeightOneSpectrum (Risch.GC.OC C),
      algebraMap (Polynomial ℚ) (Risch.GC.OC C) (CPolynomial.toPoly g) ∈ v.asIdeal →
        ∃ fw ∈ s.fins, ∃ w ∈ fw.places, Risch.GC.K.PlaceIs C w v.asIdeal)
    (Q' : HeightOneSpectrum (Risch.GC.K.OC (C.baseChange (NF P))))
    (hQ' : algebraMap (Polynomial (NF P)) (Risch.GC.K.OC (C.baseChange (NF P)))
      ((CPolynomial.toPoly g).map (algebraMap ℚ (NF P))) ∈ Q'.asIdeal) :
    ∃ fK ∈ (bcSupp F P C mc mci s).fins, ∃ wK ∈ fK.places,
      Risch.GC.K.PlaceIs (C.baseChange (NF P)) wK Q'.asIdeal := by
  classical
  set Fs := F P
  set S : IrrCertSystem (NF P) Unit := Fs.toIrrCert
  obtain ⟨hBK, -⟩ := basisFacts_bcC (K := NF P) C hB hBi
  have hspK := span_bcC (K := NF P) C hB
  -- the ℚ-place under `Q'`
  obtain ⟨v, e, he, hmem, hval⟩ := exists_under NF.isAlgebraic C (C.baseChange (NF P)) (bcMap (NF P) C)
    (bcMap_algebraMap (NF P) C) Q'
  have hloQ : LiesOver C (NF P) (.inl Q') (.inl v) e := ⟨he, hval⟩
  have hgv : algebraMap (Polynomial ℚ) (OC C) (CPolynomial.toPoly g) ∈ v.asIdeal := by
    rw [hmem, b2_bcMap_poly, HeightOneSpectrum.valuation_lt_one_iff_mem]
    have hr : (algebraMap ℚ (NF P)) = Rat.castHom (NF P) := RingHom.ext_rat _ _
    rw [hr] at hQ'
    exact hQ'
  obtain ⟨fw, hfw, w, hwm, hPw⟩ := hcov v hgv
  have hfwc := hs.fibs fw hfw
  have hwc := (Risch.GC.K.checkFibre_spec hfwc).1 w hwm
  obtain ⟨-, hb, -⟩ := b2_local_w_gen NF.isAlgebraic S₀ S Fs C B mc hs.fin hBK hc hd hspK fw.π w hwc v hPw
  obtain ⟨μk, hμk, hQμ⟩ := hb Q' e hloQ
  set πj := b2_piOf Fs fw.π w.α μk with hπj_def
  have hπj : πj ∈ b2_facs Fs (mapP fw.π) := (b2_piOf_facts Fs hwc hμk).1
  -- the ℚ fibre's position, with its multiplicities
  obtain ⟨k, hk, hfwk⟩ := List.getElem_of_mem hfw
  have hm := checkMults_zeroOnK s
  have hm' := hm
  simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
  have hkm : k < (zeroOnK s).fin.length := by rw [hm'.1.1]; exact hk
  set ms := (zeroOnK s).fin[k] with hms_def
  have hz : (fw, ms) ∈ s.fins.zip (zeroOnK s).fin := by
    have := List.getElem_mem (l := s.fins.zip (zeroOnK s).fin) (n := k) (by rw [List.length_zip]; omega)
    rw [List.getElem_zip] at this
    rw [hfwk] at this
    exact this
  have hlen : ms.length = fw.places.length := hm'.1.2 _ hz
  -- the place's position in its fibre
  obtain ⟨i, hi, hwi⟩ := List.getElem_of_mem hwm
  have hi' : i < (fw.places.zip ms).length := by rw [List.length_zip]; omega
  have hx : PlaceWK.bcAt S w μk πj ∈ (b2_H S Fs (fw, ms) πj).map Prod.fst := by
    refine List.mem_map.2 ⟨(PlaceWK.bcAt S w μk πj, ms[i]'(by omega)), ?_, rfl⟩
    refine List.mem_flatMap.2 ⟨(fw.places.zip ms)[i], List.getElem_mem hi', ?_⟩
    rw [List.getElem_zip]
    simp only [hwi]
    refine List.mem_map.2 ⟨μk, List.mem_filter.2 ⟨hμk, ?_⟩, rfl⟩
    rw [decide_eq_true_eq]
  refine ⟨⟨πj, (b2_H S Fs (fw, ms) πj).map Prod.fst, sepFK Fs C.n (MaxCert.bc mc) (fw, ms) πj⟩, ?_,
    _, hx, hQμ⟩
  unfold bcSupp
  dsimp only
  refine List.mem_map.2 ⟨(⟨πj, (b2_H S Fs (fw, ms) πj).map Prod.fst, sepFK Fs C.n (MaxCert.bc mc) (fw, ms) πj⟩,
    (b2_H S Fs (fw, ms) πj).map Prod.snd), ?_, rfl⟩
  exact List.mem_flatMap.2 ⟨(fw, ms), hz, List.mem_map.2 ⟨πj, hπj, rfl⟩⟩

end Risch.GC.C6a
