import Risch.AlgC.M3.ResDivNF3Deg
import Risch.AlgC.M3.InfPrec3
import Risch.AlgC.M2.RB.SupportNKMono

/-!
# ADR 0060 stage S3: M3-K1 `precPK_supportNK_ge3` and `wdivFunK_fibreOfNK3` (M2-S11Ka/b on K1)

Milestone 2's proofs over `resDivNFU3'`: the finite fibres are rebuilt as in milestone 2 (`rebuildK_eq_of`,
from `superF` alone); the fibre at infinity is kept (`supportNK3` is `supportNK`), and its places are the
base changes of `fibreInfOf3`'s, with the same `e`, `ys` count, `n` and `infExp`, so `infPrec3` gives
`precPK`'s clause at infinity.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.NumField

namespace Risch.AlgC.M3

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField3 inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (resField3 inp i))).toPolyK)]

/-- The fibres of `resDivOf3`'s support are `fibreOf`'s. -/
lemma resDivOf3_fib : ∀ fw ∈ (resDivOf3 F inp).2.1.fins, fw = fibreOf F inp.C fw.π := by
  intro fw hfw
  rw [resDivOf3_s] at hfw
  obtain ⟨pe, -, rfl⟩ := List.mem_map.1 hfw
  rw [fibreOf_π]

/-- The fibres of `resDivNF`'s support (at unit witnesses), as part A's base change. -/
lemma mem_resDivNFU3'_fins {fw : Risch.GC.K.FibreWK (NF (resField3 inp i)) Unit}
    (hfw : fw ∈ (resDivNFU3' F inp i).2.1.fins) :
    ∃ z ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins.zip (resDivOf3 F inp).2.2.fin,
      ∃ πj ∈ b2_facs (F (resField3 inp i)) (mapP z.1.π),
        fw = ⟨πj, (b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) z πj).map Prod.fst,
          sepFK (F (resField3 inp i)) inp.C.n (MaxCert.bc (mcPow inp.C)) z πj⟩ := by
  have e : (resDivNFU3' F inp i).2.1.fins = (b2_G (F (resField3 inp i)).toIrrCert (F (resField3 inp i))
      (sepFK (F (resField3 inp i)) inp.C.n (MaxCert.bc (mcPow inp.C)))
      ((Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins.zip (resDivOf3 F inp).2.2.fin)).map Prod.fst := rfl
  rw [e, b2_G, List.map_flatMap] at hfw
  obtain ⟨z, hz, hfw⟩ := List.mem_flatMap.1 hfw
  rw [List.map_map] at hfw
  obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hfw
  exact ⟨z, hz, πj, hπj, rfl⟩


/-- **The rebuilt places' precision**: `N′` coefficients `ys`, index at most `n`. -/
theorem rebuildK_places3 (hS : S2K inp) (N' : ℕ) (hN : 2 ≤ N')
    (fw : Risch.GC.K.FibreWK (NF (resField3 inp i)) Unit) (hfw : fw ∈ (resDivNFU3' F inp i).2.1.fins) :
    ∀ w ∈ (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N').places,
      w.ys.length = N' ∧ w.e ≤ inp.C.n := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_resDivOf3 F hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1) (resDivOf3 F inp).2.2 = true :=
    by rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf3 F inp
  obtain ⟨f, hf, hsq⟩ := squarefree_of_kumSqf hS.1
  have hn := two_le_n_of_superF hf
  obtain ⟨z, hz, πj, hπj, rfl⟩ := mem_resDivNFU3'_fins F inp i hfw
  have hzs : z.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins := (List.of_mem_zip hz).1
  have hlen : z.2.length = z.1.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
    exact hm'.1.2 z hz
  obtain ⟨hlc, hirr⟩ := b2_fibre_pi (hs.fibs _ hzs) (by omega)
  obtain ⟨fw₀, hfw₀, hz1⟩ := List.mem_map.1 hzs
  have hfib := resDivOf3_fib F inp fw₀ hfw₀
  obtain ⟨z1, z2⟩ := z
  simp only at hz1 hlen hlc hirr hπj ⊢
  subst hz1
  have hπ : (Risch.GC.K.FibreW.toK fw₀).π = fw₀.π := rfl
  rw [hπ] at hlc hirr hπj
  generalize hp : fw₀.π = π₀ at hfib hlc hirr hπj
  subst hfib
  have hl : (M1.fibreOf F inp.C π₀).places.length ≤ z2.length := by
    rw [hlen]; simp [Risch.GC.K.FibreW.toK]
  rw [rebuildK_eq_of F (resField3 inp i) inp.C hf π₀ hlc hirr z2 hl πj hπj _ N']
  intro w hw
  simp only [b2_H, List.map_flatMap, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨p, hp, a, ⟨μk, -, rfl⟩, rfl⟩ := hw
  have hp1 := (List.of_mem_zip hp).1
  simp only [Risch.GC.K.FibreW.toK, List.mem_map] at hp1
  obtain ⟨w₀, hw₀, hpw⟩ := hp1
  obtain ⟨h1, h2⟩ := fibreOfN_prec_of F inp.C hn π₀ N' hN w₀ hw₀
  simp only [PlaceWK.bcAt, List.length_map, ← hpw, Risch.GC.K.PlaceW.toK]
  exact ⟨h1, h2⟩


/-- **Each rebuilt fibre** keeps `π`, the separators and the place count, and checks. -/
theorem rebuildK_facts3 (hS : S2K inp) (S : IrrCertSystem (NF (resField3 inp i)) Unit) (N' : ℕ)
    (hN : 2 ≤ N') (fw : Risch.GC.K.FibreWK (NF (resField3 inp i)) Unit)
    (hfw : fw ∈ (resDivNFU3' F inp i).2.1.fins) :
    (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N').π = fw.π ∧
    (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N').sep = fw.sep ∧
    (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N').places.length =
      fw.places.length ∧
    Risch.GC.K.checkFibreK S (inp.C.baseChange (NF (resField3 inp i))) (OrderBasis.bc (powB inp.C.n))
      (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N') = true := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hS.1)⟩
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP3_facts (checkSuppP3_resDivOf3 F hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1) (resDivOf3 F inp).2.2 = true :=
    by rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf3 F inp
  obtain ⟨f, hf, hsq⟩ := squarefree_of_kumSqf hS.1
  have hn := two_le_n_of_superF hf
  obtain ⟨z, hz, πj, hπj, rfl⟩ := mem_resDivNFU3'_fins F inp i hfw
  have hzs : z.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf3 F inp).2.1).fins := (List.of_mem_zip hz).1
  have hlen : z.2.length = z.1.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
    exact hm'.1.2 z hz
  obtain ⟨hlc, hirr⟩ := b2_fibre_pi (hs.fibs _ hzs) (by omega)
  obtain ⟨fw₀, hfw₀, hz1⟩ := List.mem_map.1 hzs
  have hfib := resDivOf3_fib F inp fw₀ hfw₀
  obtain ⟨z1, z2⟩ := z
  simp only at hz1 hlen hlc hirr hπj ⊢
  subst hz1
  have hπ : (Risch.GC.K.FibreW.toK fw₀).π = fw₀.π := rfl
  rw [hπ] at hlc hirr hπj
  generalize hp : fw₀.π = π₀ at hfib hlc hirr hπj
  subst hfib
  have hl : (M1.fibreOf F inp.C π₀).places.length ≤ z2.length := by
    rw [hlen]; simp [Risch.GC.K.FibreW.toK]
  rw [rebuildK_eq_of F (resField3 inp i) inp.C hf π₀ hlc hirr z2 hl πj hπj _ N']
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [plK_ws, plK_ws, List.length_map, List.length_map, plK_fibreOfN F _ inp.C π₀ z2 hl πj N']
  · rw [← sepFK_fibreOfN F _ _ _ inp.C π₀ z2 hl πj N', ← checkFibreK_unit (F (resField3 inp i)).toIrrCert S]
    refine sepFK_fibre_ok_of (NF.isAlgebraic) Risch.GC.K.irrQZ (F (resField3 inp i)).toIrrCert
      (F (resField3 inp i)) inp.C (checkC01_mcPow3 inp.C hS.1) hf hsq hs.fin _ (by simp) ?_ πj ?_
    · rw [← Risch.GC.K.checkFibre_toK]
      exact M1.checkFibre_fibreOfN3 F inp.C hS.1 π₀ hlc hirr N' hN
    · simpa [Risch.GC.K.FibreW.toK, M1.fibreOfN_π] using hπj

/-- **The precision at infinity of `supportNK3`** (`infPrec3`, through the base change). -/
lemma supportNK3_inf_prec (hS : S2K inp) (N' : ℕ) :
    ((supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNFU3' F inp i).2.1 N').inf.places.all
      fun w => decide (w.e * (inp.C.baseChange (NF (resField3 inp i))).infExp *
        ((inp.C.baseChange (NF (resField3 inp i))).n - 1) < w.ys.length)) = true := by
  rw [List.all_eq_true]
  intro w hw
  have hn : (inp.C.baseChange (NF (resField3 inp i))).n = inp.C.n := rfl
  change w ∈ (resDivNFU3' F inp i).2.1.inf.places at hw
  rw [resDivNFU3'_inf] at hw
  simp only [b2_H, List.map_flatMap, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨p, hp, a, ⟨μk, -, rfl⟩, rfl⟩ := hw
  have hp1 := (List.of_mem_zip hp).1
  change p.1 ∈ ((resDivOf3 F inp).2.1.inf.places.map Risch.GC.K.PlaceW.toK) at hp1
  obtain ⟨w₀, hw₀, hpw⟩ := List.mem_map.1 hp1
  rw [resDivOf3_s] at hw₀
  have h1 := infPrec3 hS.1 w₀ hw₀
  simp only [PlaceWK.bcAt, List.length_map, ← hpw, Risch.GC.K.PlaceW.toK, decide_eq_true_eq, infExp_bc, hn]
  exact h1

end Run

end Risch.AlgC.M3

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open Risch.AlgC.M3
/-- **M3-K1-precPK_supportNK_ge (`precPK_supportNK_ge`; source: M2-S11Ka at any precision 'N' ≥ precNK n m').** Generated K1 text (ADR 0060 part 2). -/
theorem precPK_supportNK_ge3 (F : FactorDeliverable) (inp : AlgInput) (hS : S2K inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (Risch.AlgC.M3.resFactors3 inp).length)
    (h2 : 2 ≤ ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree)
    [Fact (Irreducible (Risch.AlgC.M3.resField3 inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))).toPolyK)] (m : Mults) (N' : ℕ)
    (hN' : precNK (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))).n m ≤ N') :
    precPK (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i)))
      (supportNK3 F (Risch.AlgC.M3.resField3 inp i) (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))) (resDivNF3 F Unit inp i).2.1
        N') m = true := by
  obtain ⟨T, -, -, hT, -, hn2, -⟩ := kumSqf_data hS.1
  rw [resDivNF3_unit]
  have hn : (inp.C.baseChange (NF (resField3 inp i))).n = inp.C.n := rfl
  rw [hn] at hN'
  generalize hM : maxAbsFin m = M
  have hNe : (inp.C.n + 1) * (M + 2) ≤ N' := by rw [← hM]; exact hN'
  have hN2 : 2 ≤ N' := by nlinarith
  unfold precPK
  rw [Bool.and_eq_true]
  constructor
  · rw [List.all_eq_true]
    rintro ⟨fw', ds⟩ hfd
    have hds : ds ∈ m.fin := (List.of_mem_zip hfd).2
    have hfw' := (List.of_mem_zip hfd).1
    obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hfw'
    have hdM : ∀ d ∈ ds, d.natAbs ≤ M := fun d hd => hM ▸ natAbs_le_maxAbsFin m ds hds d hd
    have hcl := clearExpK_le_abs (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N')
      ds M hdM
    rw [List.all_eq_true]
    rintro ⟨w, d⟩ hwd
    have hw := (List.of_mem_zip hwd).1
    have hd := hdM d (List.of_mem_zip hwd).2
    obtain ⟨hlen, he⟩ := rebuildK_places3 F inp i hS N' hN2 fw hfw w hw
    simp only [decide_eq_true_eq]
    rw [hlen]
    generalize clearExpK (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N') ds = c at hcl ⊢
    have h1 : c * w.e ≤ (M + 1) * inp.C.n := Nat.mul_le_mul hcl he
    have h2 : (M + 1) * inp.C.n + inp.C.n ≤ N' := by nlinarith
    refine ⟨?_, by nlinarith⟩
    have h3 : (d : ℤ) ≤ M := by have := Int.le_natAbs (a := d); omega
    have h4 : ((c * w.e : ℕ) : ℤ) ≤ ((M + 1) * inp.C.n : ℕ) := by exact_mod_cast h1
    have h6 : ((M : ℤ) + 1) * inp.C.n + M + 1 ≤ (N' : ℤ) := by
      have : (((inp.C.n + 1) * (M + 2) : ℕ) : ℤ) ≤ (N' : ℤ) := by exact_mod_cast hNe
      push_cast at this; nlinarith
    push_cast at h4 ⊢
    nlinarith
  · exact supportNK3_inf_prec F inp i hS N'
end Risch.AlgC.M2
end

section
namespace Risch.AlgC.M2
open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField
open Risch.AlgC.M3
variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (Risch.AlgC.M3.resField3 inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))).toPolyK)]
/-- **M3-K1-wdivFunK_fibreOfNK (`wdivFunK_fibreOfNK`; source: M2-S11Kb [new; review 2's H-2: 'wdivFun_fibreOfN' over 'Kᵢ', with the 'SuppFacts' transfer]).** Generated K1 text (ADR 0060 part 2). -/
theorem wdivFunK_fibreOfNK3 (F : FactorDeliverable) (inp : AlgInput) (hS : S2K inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (Risch.AlgC.M3.resFactors3 inp).length)
    (h2 : 2 ≤ ((Risch.AlgC.M3.resFactors3 inp).getD i 0).natDegree)
    [Fact (Irreducible (Risch.AlgC.M3.resField3 inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))).toPolyK)]
    (S : IrrCertSystem (NF (Risch.AlgC.M3.resField3 inp i)) Unit) (N' : ℕ) (hN : 2 ≤ N') (m : Mults) :
    (∃ (B : Risch.GC.OrderBasis (NF (Risch.AlgC.M3.resField3 inp i))) (mc : Risch.GC.MaxCert (NF (Risch.AlgC.M3.resField3 inp i)))
      (Bi : Risch.GC.OrderBasis (NF (Risch.AlgC.M3.resField3 inp i))) (mci : Risch.GC.MaxCert (NF (Risch.AlgC.M3.resField3 inp i))),
      Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))) B mc Bi mci (supportNK3 F (Risch.AlgC.M3.resField3 inp i) (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))) (resDivNF3 F Unit inp i).2.1 N')) ∧
    Risch.GC.K.checkMults (supportNK3 F (Risch.AlgC.M3.resField3 inp i) (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))) (resDivNF3 F Unit inp i).2.1 N') m = Risch.GC.K.checkMults (resDivNF3 F Unit inp i).2.1 m ∧
    Risch.GC.K.wdivFun (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))) (supportNK3 F (Risch.AlgC.M3.resField3 inp i) (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))) (resDivNF3 F Unit inp i).2.1 N') m = Risch.GC.K.wdivFun (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))) (resDivNF3 F Unit inp i).2.1 m := by
  classical
  rw [resDivNF3_unit]
  have hsN := suppFacts_resDivNFU3 F inp i hS S
  have hfacts := rebuildK_facts3 F inp i hS S N' hN
  have heq : supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNFU3' F inp i).2.1 N' =
      Risch.GC.K.repS (resDivNFU3' F inp i).2.1 ⟨(resDivNFU3' F inp i).2.1.fins.map (fun fw =>
        some (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N').places), none⟩ :=
    map_eq_repS _ _ fun fw h => ⟨(hfacts fw h).1, (hfacts fw h).2.1⟩
  have hr : Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField3 inp i))) (OrderBasis.bc (powB inp.C.n))
      (MaxCert.bc (mcPow inp.C)) (OrderBasis.bc (biInf inp.C)) (MaxCert.bc (mcInf inp.C))
      (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNFU3' F inp i).2.1 N') := by
    refine ⟨hsN.fin, hsN.span, hsN.inf, ?_, hsN.fibInf, hsN.piInf, ?_⟩
    · intro fw' hfw'
      obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hfw'
      exact (hfacts fw hfw).2.2.2
    · intro a b ha hb hab
      rw [heq] at ha hb ⊢
      have e : ∀ c, ((Risch.GC.K.repS (resDivNFU3' F inp i).2.1 ⟨(resDivNFU3' F inp i).2.1.fins.map (fun fw =>
          some (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N').places), none⟩).fins[c]?.map
            (fun x : Risch.GC.K.FibreWK (NF (resField3 inp i)) Unit => x.π)) =
          ((resDivNFU3' F inp i).2.1.fins[c]?.map (fun x : Risch.GC.K.FibreWK (NF (resField3 inp i)) Unit => x.π)) :=
          fun c => by
        rw [← List.getElem?_map, ← List.getElem?_map, Risch.GC.K.repS_map_π]
      have hl : ∀ (r : Risch.GC.K.SRepK (NF (resField3 inp i)) Unit),
          (Risch.GC.K.repS (resDivNFU3' F inp i).2.1 r).fins.length = (resDivNFU3' F inp i).2.1.fins.length :=
        fun r => by simp [Risch.GC.K.repS]
      rw [e, e]
      exact hsN.dist a b (by rw [hl] at ha; exact ha) (by rw [hl] at hb; exact hb) hab
  refine ⟨⟨_, _, _, _, hr⟩, ?_, ?_⟩
  · exact checkMults_map _ _ (fun fw h => (hfacts fw h).2.2.1) m
  · rw [heq]
    exact Risch.GC.K.wdivFun_repS_of _ _ _ _ _ _ m hsN (heq ▸ hr)
end Risch.AlgC.M2
end
