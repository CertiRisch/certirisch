import Risch.GK.BC.FibreBC3
set_option linter.unusedSectionVars false
namespace Risch.GK.BC
open Polynomial CompPoly Risch.GC Risch.AlgC IsDedekindDomain
open Risch.AlgC (IrrCertSystem FactorSystem FactorDeliverable)

variable {K₀ K : Type} [Field K₀] [DecidableEq K₀] [CharZero K₀] [Field K] [DecidableEq K] [CharZero K]
variable (φ : K₀ →+* K) {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]
theorem suppFacts_b2_P (S₀ : IrrCertSystem K₀ W₀) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve K₀) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (CM.mapC φ C).toPolyK)]
    (hn : 2 ≤ C.n) (B : OrderBasis K₀) (mc : MaxCert K₀) (Bi : OrderBasis K₀) (mci : MaxCert K₀)
    (hBK : Risch.GC.K.BasisFacts (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc))
    (hspK : ((CM.mapB φ) B).span (CM.mapC φ C) =
      (integralClosure (Polynomial K) (FF (CM.mapC φ C))).toSubmodule)
    (hBKi : Risch.GC.K.BasisFacts (CM.mapC φ C).atInf ((CM.mapB φ) Bi) ((CM.mapMC φ) mci))
    (s' : Risch.GC.K.WSuppK K₀ W₀) (hs : Risch.GC.K.SuppFacts S₀ C B mc Bi mci s')
    (m : Mults) (hm : Risch.GC.K.checkMults s' m = true)
    (sepF : Risch.GC.K.FibreWK K₀ W₀ × List ℤ → Poly K → List (List (Poly K)))
    (hsepF : ∀ z ∈ s'.fins.zip m.fin, ∀ πj ∈ b2_facs Fs ((CM.pm φ) z.1.π),
      Risch.GC.K.checkFibreK S (CM.mapC φ C) ((CM.mapB φ) B)
        ⟨πj, (b2_H φ S Fs z πj).map Prod.fst, sepF z πj⟩ = true)
    (finf : Risch.GC.K.FibreWK K W)
    (hinf : Risch.GC.K.checkFibreK S (CM.mapC φ C).atInf ((CM.mapB φ) Bi) finf = true)
    (hpi : finf.π = pXK) :
    Risch.GC.K.SuppFacts S (CM.mapC φ C) ((CM.mapB φ) B) ((CM.mapMC φ) mc)
      ((CM.mapB φ) Bi) ((CM.mapMC φ) mci)
      ⟨(b2_G φ S Fs sepF (s'.fins.zip m.fin)).map Prod.fst, finf⟩ := by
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
  · have hnd : (((b2_G φ S Fs sepF (s'.fins.zip m.fin)).map Prod.fst).map (·.π)).Nodup := by
      have hmap : ((b2_G φ S Fs sepF (s'.fins.zip m.fin)).map Prod.fst).map (·.π) = Z.flatMap fun z => b2_facs Fs ((CM.pm φ) z.1.π) := by
        simp [b2_G, List.map_flatMap, List.map_map, Function.comp_def, hZdef]
      rw [hmap, List.nodup_flatMap]
      refine ⟨fun z hz => b2_facs_nodup Fs (b2_mapP_ne_zero φ (hZpi z hz).1), ?_⟩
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
      have hcopK := hcop.map (Polynomial.mapRingHom φ)
      have hd1 := b2_facs_dvd Fs (b2_mapP_ne_zero φ lci) hq1
      have hd2 := b2_facs_dvd Fs (b2_mapP_ne_zero φ lcj) hq2
      rw [ebc_toPoly_mapP] at hd1 hd2
      exact (b2_facs_irr Fs (b2_mapP_ne_zero φ lci) hq1).not_isUnit (hcopK.isUnit_of_dvd' hd1 hd2)
    intro i j hi hj hij heq
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at heq
    simp only [Option.map_some, Option.getD_some] at heq
    have hi2 : i < (((b2_G φ S Fs sepF (s'.fins.zip m.fin)).map Prod.fst).map (·.π)).length := by simpa using hi
    have hj2 : j < (((b2_G φ S Fs sepF (s'.fins.zip m.fin)).map Prod.fst).map (·.π)).length := by simpa using hj
    exact hij ((List.Nodup.getElem_inj_iff hnd (hi := hi2) (hj := hj2)).1 (by simpa using heq))

end Risch.GK.BC
