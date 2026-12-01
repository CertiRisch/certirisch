import Risch.AlgC.M2.RB.SupportNKShape
import Risch.AlgC.M2.RB.ResDivKBasic
import Risch.GC.K.Rep

/-!
# ADR 0058 part B, B3: M2-S11Kb `wdivFunK_fibreOfNK` (the precision transfer over `Kᵢ`)

Milestone 1's `wdivFun_fibreOfN` over `Kᵢ`. Each fibre of `resDivNF`'s support is part A's
base-changed fibre of a `fibreOf` fibre; `supportNK` rebuilds it as the base-changed fibre of
`fibreOfN … N′` with the same `π` and separators (`rebuildK_eq`), so the rebuilt support is
G5's `repS` of the old one. The rebuilt fibres check (`sepFK_fibre_ok` on the ℚ fibre at `N′`,
milestone 1's `checkFibre_fibreOfN`), the place counts are unchanged (`plK_fibreOfN`), and
G5's `wdivFun_repS_of` (over `K`) gives the divisor.
-/

set_option linter.unusedSectionVars false

open Polynomial CompPoly Risch.GC Risch.G5 Risch.GCInt Risch.AlgC Risch.AlgC.M1 Risch.NumField

namespace Risch.AlgC.M2

section Generic

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] {W : Type} [Inhabited W]

/-- A support rebuilt fibre by fibre, keeping each `π` and separator list, is G5's `repS`. -/
lemma map_eq_repS (s : Risch.GC.K.WSuppK K W) (g : Risch.GC.K.FibreWK K W → Risch.GC.K.FibreWK K W)
    (hg : ∀ fw ∈ s.fins, (g fw).π = fw.π ∧ (g fw).sep = fw.sep) :
    (⟨s.fins.map g, s.inf⟩ : Risch.GC.K.WSuppK K W) =
      Risch.GC.K.repS s ⟨s.fins.map (fun fw => some (g fw).places), none⟩ := by
  simp only [Risch.GC.K.repS, Risch.GC.K.WSuppK.mk.injEq]
  refine ⟨List.ext_getElem (by simp) fun j h1 h2 => ?_, rfl⟩
  have hj : j < s.fins.length := by simpa using h1
  obtain ⟨e1, e2⟩ := hg _ (List.getElem_mem hj)
  simp only [List.getElem_map, List.getElem_mapIdx, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, Risch.GC.K.repFibre]
  rw [← e1, ← e2]

/-- `checkMults` reads only the places' counts. -/
lemma checkMults_map (s : Risch.GC.K.WSuppK K W) (g : Risch.GC.K.FibreWK K W → Risch.GC.K.FibreWK K W)
    (hg : ∀ fw ∈ s.fins, (g fw).places.length = fw.places.length) (m : Mults) :
    Risch.GC.K.checkMults ⟨s.fins.map g, s.inf⟩ m = Risch.GC.K.checkMults s m := by
  unfold Risch.GC.K.checkMults
  simp only [List.length_map]
  rw [M1.zip_map_left', List.all_map]
  congr 2
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro hh p hp
    have := hh p hp
    simp only [Function.comp_apply, hg p.1 (List.of_mem_zip hp).1] at this
    exact this
  · intro hh p hp
    simp only [Function.comp_apply, hg p.1 (List.of_mem_zip hp).1]
    exact hh p hp

end Generic

section Run

variable (F : FactorDeliverable) (inp : AlgInput) (i : ℕ) [Fact (Irreducible (resField inp i).poly)]
  [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]

/-- The fibres of `resDivNF`'s support (at unit witnesses), as part A's base change. -/
lemma mem_resDivNFU_fins {fw : Risch.GC.K.FibreWK (NF (resField inp i)) Unit}
    (hfw : fw ∈ (resDivNFU F inp i).2.1.fins) :
    ∃ z ∈ (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins.zip (resDivOf F inp).2.2.fin,
      ∃ πj ∈ b2_facs (F (resField inp i)) (mapP z.1.π),
        fw = ⟨πj, (b2_H (F (resField inp i)).toIrrCert (F (resField inp i)) z πj).map Prod.fst,
          sepFK (F (resField inp i)) inp.C.n (MaxCert.bc (mcPow inp.C)) z πj⟩ := by
  have e : (resDivNFU F inp i).2.1.fins = (b2_G (F (resField inp i)).toIrrCert (F (resField inp i))
      (sepFK (F (resField inp i)) inp.C.n (MaxCert.bc (mcPow inp.C)))
      ((Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins.zip (resDivOf F inp).2.2.fin)).map Prod.fst := rfl
  rw [e, b2_G, List.map_flatMap] at hfw
  obtain ⟨z, hz, hfw⟩ := List.mem_flatMap.1 hfw
  rw [List.map_map] at hfw
  obtain ⟨πj, hπj, rfl⟩ := List.mem_map.1 hfw
  exact ⟨z, hz, πj, hπj, rfl⟩

/-- **Each rebuilt fibre** keeps `π`, the separators and the place count, and checks. -/
theorem rebuildK_facts (hS : S2 inp) (S : IrrCertSystem (NF (resField inp i)) Unit) (N' : ℕ)
    (hN : 2 ≤ N') (fw : Risch.GC.K.FibreWK (NF (resField inp i)) Unit)
    (hfw : fw ∈ (resDivNFU F inp i).2.1.fins) :
    (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N').π = fw.π ∧
    (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N').sep = fw.sep ∧
    (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N').places.length =
      fw.places.length ∧
    Risch.GC.K.checkFibreK S (inp.C.baseChange (NF (resField inp i))) (OrderBasis.bc (powB inp.C.n))
      (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N') = true := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS.1)⟩
  have hs := Risch.GC.suppFacts_toK inp.C (checkSuppP_facts (checkSuppP_resDivOf F hS.1 hS.2))
  have hm : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1) (resDivOf F inp).2.2 = true :=
    by rw [Risch.GC.K.checkMults_toK]; exact checkMults_resDivOf F inp
  obtain ⟨f, hf, -⟩ := M1.squarefree_of_superM1 hS.1
  have hn := two_le_n_of_superF hf
  obtain ⟨z, hz, πj, hπj, rfl⟩ := mem_resDivNFU_fins F inp i hfw
  have hzs : z.1 ∈ (Risch.GC.K.WSupp.toK (resDivOf F inp).2.1).fins := (List.of_mem_zip hz).1
  have hlen : z.2.length = z.1.places.length := by
    have hm' := hm
    simp only [Risch.GC.K.checkMults, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm'
    exact hm'.1.2 z hz
  obtain ⟨hlc, hirr⟩ := b2_fibre_pi (hs.fibs _ hzs) (by omega)
  obtain ⟨fw₀, hfw₀, hz1⟩ := List.mem_map.1 hzs
  have hfib := resDivOf_fib F inp fw₀ hfw₀
  obtain ⟨z1, z2⟩ := z
  simp only at hz1 hlen hlc hirr hπj ⊢
  subst hz1
  have hπ : (Risch.GC.K.FibreW.toK fw₀).π = fw₀.π := rfl
  rw [hπ] at hlc hirr hπj
  generalize hp : fw₀.π = π₀ at hfib hlc hirr hπj
  subst hfib
  have hl : (M1.fibreOf F inp.C π₀).places.length ≤ z2.length := by
    rw [hlen]; simp [Risch.GC.K.FibreW.toK]
  rw [rebuildK_eq F (resField inp i) inp.C hS.1 π₀ hlc hirr z2 hl πj hπj _ N']
  refine ⟨rfl, rfl, ?_, ?_⟩
  · rw [plK_ws, plK_ws, List.length_map, List.length_map, plK_fibreOfN F _ inp.C π₀ z2 hl πj N']
  · rw [← sepFK_fibreOfN F _ _ _ inp.C π₀ z2 hl πj N', ← checkFibreK_unit (F (resField inp i)).toIrrCert S]
    refine sepFK_fibre_ok (NF.isAlgebraic) Risch.GC.K.irrQZ (F (resField inp i)).toIrrCert
      (F (resField inp i)) inp.C hS.1 hs.fin _ (by simp) ?_ πj ?_
    · rw [← Risch.GC.K.checkFibre_toK]
      exact M1.checkFibre_fibreOfN F inp.C hS.1 π₀ hlc hirr N' hN
    · simpa [Risch.GC.K.FibreW.toK, M1.fibreOfN_π] using hπj

/-- **M2-S11Kb (new; review 2's H-2: `wdivFun_fibreOfN` over `Kᵢ`, with the `SuppFacts` transfer).**
At any precision `N' ≥ 2` the rebuilt support satisfies `SuppFacts`, the multiplicities' check is
unchanged, and so is the divisor. -/
theorem wdivFunK_fibreOfNK (F : FactorDeliverable) (inp : AlgInput) (hS : S2 inp)
    (hlen : inp.num.length ≤ inp.C.n) (i : ℕ) (hi : i < (resFactors inp).length)
    (h2 : 2 ≤ ((resFactors inp).getD i 0).natDegree)
    [Fact (Irreducible (resField inp i).poly)]
    [Fact (Irreducible (inp.C.baseChange (NF (resField inp i))).toPolyK)]
    (S : IrrCertSystem (NF (resField inp i)) Unit) (N' : ℕ) (hN : 2 ≤ N') (m : Mults) :
    (∃ (B : Risch.GC.OrderBasis (NF (resField inp i))) (mc : Risch.GC.MaxCert (NF (resField inp i)))
      (Bi : Risch.GC.OrderBasis (NF (resField inp i))) (mci : Risch.GC.MaxCert (NF (resField inp i))),
      Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField inp i))) B mc Bi mci (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 N')) ∧
    Risch.GC.K.checkMults (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 N') m = Risch.GC.K.checkMults (resDivNF F Unit inp i).2.1 m ∧
    Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 N') m = Risch.GC.K.wdivFun (inp.C.baseChange (NF (resField inp i))) (resDivNF F Unit inp i).2.1 m := by
  classical
  rw [resDivNF_unit]
  have hsN := suppFacts_resDivNFU F inp i hS S
  have hfacts := rebuildK_facts F inp i hS S N' hN
  have heq : supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNFU F inp i).2.1 N' =
      Risch.GC.K.repS (resDivNFU F inp i).2.1 ⟨(resDivNFU F inp i).2.1.fins.map (fun fw =>
        some (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N').places), none⟩ :=
    map_eq_repS _ _ fun fw h => ⟨(hfacts fw h).1, (hfacts fw h).2.1⟩
  have hr : Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField inp i))) (OrderBasis.bc (powB inp.C.n))
      (MaxCert.bc (mcPow inp.C)) (OrderBasis.bc (biInf inp.C)) (MaxCert.bc (mcInf inp.C))
      (supportNK F (resField inp i) (inp.C.baseChange (NF (resField inp i))) (resDivNFU F inp i).2.1 N') := by
    refine ⟨hsN.fin, hsN.span, hsN.inf, ?_, hsN.fibInf, hsN.piInf, ?_⟩
    · intro fw' hfw'
      obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hfw'
      exact (hfacts fw hfw).2.2.2
    · intro a b ha hb hab
      rw [heq] at ha hb ⊢
      have e : ∀ c, ((Risch.GC.K.repS (resDivNFU F inp i).2.1 ⟨(resDivNFU F inp i).2.1.fins.map (fun fw =>
          some (rebuildK (resField inp i) F (inp.C.baseChange (NF (resField inp i))) fw N').places), none⟩).fins[c]?.map
            (fun x : Risch.GC.K.FibreWK (NF (resField inp i)) Unit => x.π)) =
          ((resDivNFU F inp i).2.1.fins[c]?.map (fun x : Risch.GC.K.FibreWK (NF (resField inp i)) Unit => x.π)) :=
          fun c => by
        rw [← List.getElem?_map, ← List.getElem?_map, Risch.GC.K.repS_map_π]
      have hl : ∀ (r : Risch.GC.K.SRepK (NF (resField inp i)) Unit),
          (Risch.GC.K.repS (resDivNFU F inp i).2.1 r).fins.length = (resDivNFU F inp i).2.1.fins.length :=
        fun r => by simp [Risch.GC.K.repS]
      rw [e, e]
      exact hsN.dist a b (by rw [hl] at ha; exact ha) (by rw [hl] at hb; exact hb) hab
  refine ⟨⟨_, _, _, _, hr⟩, ?_, ?_⟩
  · exact checkMults_map _ _ (fun fw h => (hfacts fw h).2.2.1) m
  · rw [heq]
    exact Risch.GC.K.wdivFun_repS_of _ _ _ _ _ _ m hsN (heq ▸ hr)

end Run

end Risch.AlgC.M2
