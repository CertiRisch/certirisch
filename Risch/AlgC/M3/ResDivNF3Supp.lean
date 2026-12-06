import Risch.AlgC.M3.FacsX
import Risch.AlgC.M3.ResDivNF3Defs
import Risch.AlgC.M3.ResDivSupp3

/-!
# ADR 0060 stage S3: `resDivNF3`'s support satisfies `SuppFacts` (`resDivNF_spec3`, first part)

* `suppFacts_b2_inf` (general): milestone 2's `suppFacts_b2` from `_of` inputs, with the fibre at infinity
  a parameter (its check supplied);
* `checkFibreK_infNF3`: the fibre at infinity of `resDivNFU3'` (part A's base change over `π = t` with
  `sepFK` in `biInf`'s coordinates) checks: `sepFK_fibre_named` on `C.atInf`, its sum condition
  `b2_sum_pX`;
* `suppFacts_resDivNFU3'`: the support part over `Kᵢ`.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField IsDedekindDomain

namespace Risch.AlgC.M2
variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]
  {W₀ : Type} [Inhabited W₀]

theorem suppFacts_b2_inf (S₀ : IrrCertSystem ℚ W₀) (S : IrrCertSystem K W) (Fs : FactorSystem K)
    (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible (C.baseChange K).toPolyK)]
    (hC01 : M1.checkC01 C (powB C.n) (M1.mcPow C) = true)
    (hC01i : M1.checkC01 C.atInf (M1.biInf C) (M1.mcInf C) = true) {f : Poly ℚ} (hf : Risch.G5.superF C = some f)
    (hsq : Squarefree (CPolynomial.toPoly f)) (s' : Risch.GC.K.WSuppK ℚ W₀)
    (hs : Risch.GC.K.SuppFacts S₀ C (powB C.n) (M1.mcPow C) (M1.biInf C) (M1.mcInf C) s')
    (m : Mults) (hm : Risch.GC.K.checkMults s' m = true)
    (sepF : Risch.GC.K.FibreWK ℚ W₀ × List ℤ → Poly K → List (List (Poly K)))
    (hsepF : ∀ z ∈ s'.fins.zip m.fin, ∀ πj ∈ b2_facs Fs (mapP z.1.π),
      Risch.GC.K.checkFibreK S (C.baseChange K) (OrderBasis.bc (powB C.n))
        ⟨πj, (b2_H S Fs z πj).map Prod.fst, sepF z πj⟩ = true)
    (finf : Risch.GC.K.FibreWK K W)
    (hinf : Risch.GC.K.checkFibreK S (C.baseChange K).atInf (OrderBasis.bc (M1.biInf C)) finf = true)
    (hpi : finf.π = pXK) :
    Risch.GC.K.SuppFacts S (C.baseChange K) (OrderBasis.bc (powB C.n)) (MaxCert.bc (M1.mcPow C))
      (OrderBasis.bc (M1.biInf C)) (MaxCert.bc (M1.mcInf C))
      ⟨(b2_G S Fs sepF (s'.fins.zip m.fin)).map Prod.fst, finf⟩ := by
  classical
  have hn := two_le_n_of_superF hf
  set Z := s'.fins.zip m.fin with hZdef
  have hZfib : ∀ z ∈ Z, z.1 ∈ s'.fins := fun z hz => (List.of_mem_zip hz).1
  have hZchk : ∀ z ∈ Z, Risch.GC.K.checkFibreK S₀ C (powB C.n) z.1 = true := fun z hz =>
    hs.fibs _ (hZfib z hz)
  have hZpi : ∀ z ∈ Z, z.1.π.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly z.1.π) := fun z hz =>
    b2_fibre_pi (hZchk z hz) (by omega)
  refine ⟨cb_basisFacts_powB_of K C hC01, cb_powB_span_of K C hf hsq, cb_basisFacts_biInf_of K C hC01i, ?_,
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

end Risch.AlgC.M2

namespace Risch.AlgC.M3

open Risch.AlgC.M2

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 inp i).poly)]

/-- **The fibre at infinity of `resDivNFU3'` checks** over `Kᵢ` (against `biInf`). -/
theorem checkFibreK_infNF3 (hS : S2K inp) [Fact (Irreducible (inp.C.baseChange (NF (resField3 inp i))).toPolyK)] :
    Risch.GC.K.checkFibreK (F (resField3 inp i)).toIrrCert (inp.C.baseChange (NF (resField3 inp i))).atInf
      (OrderBasis.bc (biInf inp.C)) (resDivNFU3' F inp i).2.1.inf = true := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  haveI : Fact (Irreducible (inp.C.atInf.baseChange (NF (resField3 inp i))).toPolyK) := by
    rw [← atInf_baseChange]; infer_instance
  obtain ⟨T, s0, t0, hT, -, hn2, -⟩ := kumSqf_data hS.1
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_resDivOf3 F hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1) (resDivOf3 F inp).2.2 = true := by
    rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf3 F inp
  have hlen : (resDivOf3 F inp).2.2.inf.length = (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.places.length := by
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.2
  have hπ : (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.π = pX := hs.piInf
  have hBK : Risch.GC.K.BasisFacts (inp.C.atInf.baseChange (NF (resField3 inp i)))
      (OrderBasis.bc (K := NF (resField3 inp i)) (biInf inp.C)) (MaxCert.bc (mcInf inp.C)) :=
    cb_basisFacts_transfer inp.C.atInf _ (bcMap _ inp.C.atInf) (bcMap_y _ inp.C.atInf)
      (bcMap_algebraMap _ inp.C.atInf) rfl rfl
      (Risch.K0.Wrap.basisFacts_toK (M1.checkC01_basis (checkC01_mcInf3 inp.C hS.1)))
  show Risch.GC.K.checkFibreK _ _ _ ⟨(b2_facs (F (resField3 inp i)) (mapP (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.π)).headD pXK, _, _⟩ = true
  rw [hπ, b2_facs_pX, List.headD_cons, atInf_baseChange]
  exact sepFK_fibre_named Risch.GC.K.irrQZ _ _ inp.C.atInf (by show 1 ≤ inp.C.n; omega) hs.inf hBK
    ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf, (resDivOf3 F inp).2.2.inf) hlen hs.fibInf pXK (by rw [hπ, b2_facs_pX]; simp)
    (b2_sum_pX _ _ _ _ hlen hs.fibInf hπ)
    (fun w _ => by
      rw [show (pXK : Poly (NF (resField3 inp i))).natDegree = 1 by
        rw [CPolynomial.natDegree_toPoly, show CPolynomial.toPoly (pXK : Poly (NF (resField3 inp i))) = X
          from CPolynomial.X_toPoly, natDegree_X], Nat.mod_one])

/-- At unit witnesses `resDivNF3` is its core `resDivNFU3'`. -/
theorem resDivNF3_unit : resDivNF3 F Unit inp i = resDivNFU3' F inp i := by
  rw [resDivNF3, dif_pos ⟨()⟩, WSuppK.mapWit_unit, resDivNFC3_eq]

theorem resDivNFU3_eq : resDivNFU3 F inp i = resDivNFU3' F inp i := resDivNF3_unit F inp i

/-- **`SuppFacts` for `resDivNF3`'s support** over `Kᵢ` (any unit certificate system). -/
theorem suppFacts_resDivNFU3 (hS : S2K inp) [Fact (Irreducible (inp.C.baseChange (NF (resField3 inp i))).toPolyK)]
    (S : IrrCertSystem (NF (resField3 inp i)) Unit) :
    Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField3 inp i))) (OrderBasis.bc (powB inp.C.n))
      (MaxCert.bc (mcPow inp.C)) (OrderBasis.bc (biInf inp.C)) (MaxCert.bc (mcInf inp.C))
      (resDivNFU3' F inp i).2.1 := by
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  obtain ⟨T, s0, t0, hT, hbez, hn2, hd2⟩ := kumSqf_data hS.1
  obtain ⟨T', hT', hsq⟩ := squarefree_of_kumSqf hS.1
  obtain rfl : T' = T := Option.some.inj (hT'.symm.trans hT)
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_resDivOf3 F hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1) (resDivOf3 F inp).2.2 = true := by
    rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf3 F inp
  refine suppFacts_unit (F (resField3 inp i)).toIrrCert S ?_
  refine suppFacts_b2_inf Risch.GC.K.irrQZ (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) inp.C
    (checkC01_mcPow3 inp.C hS.1) (checkC01_mcInf3 inp.C hS.1) hT' hsq _ hs _ hm _ (fun z hz πj hπj => ?_)
    _ (checkFibreK_infNF3 F inp i hS) ?_
  · have hzs : z.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins := (List.of_mem_zip hz).1
    have hlen : z.2.length = z.1.places.length := by
      have hm' := hm
      simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
      exact hm'.1.2 z hz
    exact sepFK_fibre_ok_of (NF.isAlgebraic) Risch.GC.K.irrQZ (F (resField3 inp i)).toIrrCert
      (F (resField3 inp i)) inp.C (checkC01_mcPow3 inp.C hS.1) hT' hsq hs.fin z hlen (hs.fibs _ hzs) πj hπj
  · show (b2_facs (F (resField3 inp i)) (mapP (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.π)).headD pXK = pXK
    rw [show (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).inf.π = pX from hs.piInf, b2_facs_pX]; rfl

end Run

end Risch.AlgC.M3
