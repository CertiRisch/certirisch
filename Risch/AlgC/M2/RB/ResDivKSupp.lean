import Risch.AlgC.M2.RB.ResDivKBasic
import Risch.AlgC.M2.B2
import Risch.G5.K.WFibre2

/-!
# ADR 0058 part B, B3: `resDivNF`'s support satisfies `SuppFacts` (towards M2-S19K)

`resDivNFU`'s support is part A's base-changed support `b2_sK` with the computed separators `sepFK`.
Part A's `b2_main` proves `SuppFacts` for `b2_sK` with existentially chosen separators; its argument
takes them only through "each `Kᵢ`-fibre checks" (`suppFacts_b2`, below, part A's text with the
separators as a parameter). Each fibre's places and count are part A's (`b2_fibre_ok`); the computed
separators pass by their semantic readings (`mem_iff_reading_of`, `notmem_reading_of`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.AlgC.M2

open CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1
open IsDedekindDomain

section SuppB2

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

/-- **`b2_main`'s `SuppFacts`, the separators a parameter.** -/
theorem suppFacts_b2 (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (h : M1.superM1 C = true) (s' : Risch.GC.K.WSuppK ℚ W₀)
    (hs : Risch.GC.K.SuppFacts S₀ C (powB C.n) (M1.mcPow C) (M1.biInf C) (M1.mcInf C) s')
    (m : Mults) (hm : Risch.GC.K.checkMults s' m = true)
    (sepF : Risch.GC.K.FibreWK ℚ W₀ × List ℤ → Poly K → List (List (Poly K)))
    (hsepF : ∀ z ∈ s'.fins.zip m.fin, ∀ πj ∈ b2_facs Fs (mapP z.1.π),
      Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc (powB C.n))
        ⟨πj, (b2_H S Fs z πj).map Prod.fst, sepF z πj⟩ = true) :
    Risch.GC.K.SuppFacts S (C.baseChange K) (OrderBasis.bc (powB C.n)) (MaxCert.bc (M1.mcPow C))
      (OrderBasis.bc (M1.biInf C)) (MaxCert.bc (M1.mcInf C)) (b2_sK S Fs sepF s' m) := by
  classical
  obtain ⟨T, st, tt, hT, hgw, hn, -⟩ := M1.superM1_data h
  set Z := s'.fins.zip m.fin with hZdef
  have hZfib : ∀ z ∈ Z, z.1 ∈ s'.fins := fun z hz => (List.of_mem_zip hz).1
  have hZchk : ∀ z ∈ Z, Risch.GC.K.checkFibreK S₀ C (powB C.n) z.1 = true := fun z hz =>
    hs.fibs _ (hZfib z hz)
  have hZpi : ∀ z ∈ Z, z.1.π.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly z.1.π) := fun z hz =>
    b2_fibre_pi (hZchk z hz) (by omega)
  refine ⟨cb_basisFacts_powB K C h, cb_powB_span K C h, cb_basisFacts_biInf K C h, ?_,
      b2_inf_ok S₀ S C h hs, rfl, ?_⟩
  · intro fw hfw
    simp only [b2_sK, b2_G, List.map_flatMap, List.map_map, List.mem_flatMap, List.mem_map,
      Function.comp_apply] at hfw
    obtain ⟨z, hz, πj, hπ, rfl⟩ := hfw
    exact hsepF z hz πj hπ
  · have hnd : ((b2_sK S Fs sepF s' m).fins.map (·.π)).Nodup := by
      have hmap : (b2_sK S Fs sepF s' m).fins.map (·.π) = Z.flatMap fun z => b2_facs Fs (mapP z.1.π) := by
        simp [b2_sK, b2_G, List.map_flatMap, List.map_map, Function.comp_def, hZdef]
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
    have hi2 : i < ((b2_sK S Fs sepF s' m).fins.map (·.π)).length := by simpa using hi
    have hj2 : j < ((b2_sK S Fs sepF s' m).fins.map (·.π)).length := by simpa using hj
    exact hij ((List.Nodup.getElem_inj_iff hnd (hi := hi2) (hj := hj2)).1 (by simpa using heq))

end SuppB2

end Risch.AlgC.M2
