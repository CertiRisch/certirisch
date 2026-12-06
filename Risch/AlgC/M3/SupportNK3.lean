import Risch.AlgC.M3.ResDivNF3Deg
import Risch.AlgC.M3.InfPrec3
import Risch.AlgC.M3.RebuildInf3
import Risch.AlgC.M2.RB.SupportNKMono

/-!
# ADR 0060 stage S3: M3-K1 `precPK_supportNK_ge3` and `wdivFunK_fibreOfNK3` (M2-S11Ka/b on K1)

Milestone 2's proofs over `resDivNFU3'`: the finite fibres are rebuilt as in milestone 2 (`rebuildK_eq_of`,
from `superF` alone). Since S5b2 (M3-D16 v2, §11ac) the fibre at infinity is rebuilt too (`rebuildInfK3`): its places
are the base changes of `fibreInfAt3 C N′`'s, with `#ys = max (infN3, N′)` (`RebuildInf3`), so `precNK3 ≤ N′` gives
`precPK3`'s clause at infinity (`supportNK3_inf_prec3`). The rebuilt fibre is a `repS` of `resDivNFU3'`'s (same `π`,
separators and place count), so `wdivFun` is unchanged.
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

lemma natAbs_le_maxAbsInf (m : Mults) (x : ℤ) (hx : x ∈ m.inf) : x.natAbs ≤ maxAbsInf m :=
  le_foldl_max_of_mem _ 0 _ (List.mem_map.2 ⟨x, hx, rfl⟩)

lemma abs_minInf_le (m : Mults) : |minInf m.inf| ≤ (maxAbsInf m : ℤ) := by
  have hA : ∀ x ∈ m.inf, |x| ≤ (maxAbsInf m : ℤ) := fun x hx => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_le_maxAbsInf m x hx
  have h0 : (0 : ℤ) ≤ maxAbsInf m := by positivity
  have key : ∀ (l : List ℤ) (a : ℤ), (∀ x ∈ l, |x| ≤ (maxAbsInf m : ℤ)) → |a| ≤ maxAbsInf m →
      |l.foldl min a| ≤ maxAbsInf m := by
    intro l; induction l with
    | nil => intro a _ ha; simpa using ha
    | cons y l ih =>
      intro a hl ha
      rw [List.foldl_cons]
      refine ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
      have hy := hl y (List.mem_cons_self ..)
      rw [abs_le] at ha hy ⊢
      constructor
      · exact le_min ha.1 hy.1
      · exact le_trans (min_le_left _ _) ha.2
  unfold minInf
  refine key _ _ hA ?_
  cases hm : m.inf with
  | nil => simpa using h0
  | cons y l => exact hA y (by rw [hm]; exact List.mem_cons_self ..)

/-- **The precision at infinity of `supportNK3` v2:** with `n·(A + E·n) + A + 1 ≤ N′`, every rebuilt place satisfies
`precPK3`'s clause for any reading index `K` with `K − dδ ≤ A + E·(n − 1)`. -/
lemma supportNK3_inf_prec3 (hS : S2K inp) (m : Mults) (N' : ℕ)
    (hN' : inp.C.n * (maxAbsInf m + inp.C.infExp * inp.C.n) + maxAbsInf m + 1 ≤ N') (Kd : ℤ)
    (hKd : Kd ≤ maxAbsInf m + inp.C.infExp * (inp.C.n - 1 : ℕ)) :
    ((supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNFU3' F inp i).2.1 N').inf.places.zip
      m.inf).all (fun wm => decide ((wm.1.e : ℤ) * Kd + wm.2 < wm.1.ys.length)) = true := by
  obtain ⟨hn2, hDn, he1, heg, -⟩ := inf3_ctx hS.1
  have hg1 : 0 < (infData3 inp.C).g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at heg; omega)
  have hen : (infData3 inp.C).e ≤ inp.C.n := by rw [← hDn, ← heg]; exact Nat.le_mul_of_pos_right _ hg1
  rw [List.all_eq_true]
  rintro ⟨w, mw⟩ hwm
  have hw := (List.of_mem_zip hwm).1
  have hmw := natAbs_le_maxAbsInf m mw (List.of_mem_zip hwm).2
  change w ∈ (rebuildInfK3 (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i)))
    (resDivNFU3' F inp i).2.1.inf N').places at hw
  rw [rebuildInfK3_eq F inp i N'] at hw
  obtain ⟨hys, he⟩ := rebuildInf3_places F inp i N' w hw
  simp only [decide_eq_true_eq, hys, he]
  set A := maxAbsInf m
  set E := inp.C.infExp
  have hNle : (N' : ℤ) ≤ (max (infN3 (infData3 inp.C)) N' : ℕ) := by exact_mod_cast le_max_right _ _
  have hmwZ : mw ≤ (A : ℤ) := by have := Int.le_natAbs (a := mw); omega
  have hKd' : ((infData3 inp.C).e : ℤ) * Kd ≤ inp.C.n * (A + E * inp.C.n) := by
    by_cases hK : Kd ≤ 0
    · have : ((infData3 inp.C).e : ℤ) * Kd ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hK
      have : (0 : ℤ) ≤ inp.C.n * (A + E * inp.C.n) := by positivity
      linarith
    · push Not at hK
      have h1 : Kd ≤ (A : ℤ) + E * inp.C.n := by
        have : ((inp.C.n - 1 : ℕ) : ℤ) ≤ inp.C.n := by exact_mod_cast Nat.sub_le _ _
        nlinarith [(Nat.cast_nonneg E : (0 : ℤ) ≤ E)]
      calc ((infData3 inp.C).e : ℤ) * Kd ≤ inp.C.n * Kd :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hen) hK.le
        _ ≤ inp.C.n * (A + E * inp.C.n) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hN'Z : ((inp.C.n * (A + E * inp.C.n) + A + 1 : ℕ) : ℤ) ≤ N' := by exact_mod_cast hN'
  push_cast at hN'Z
  linarith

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
    (hN' : Risch.AlgC.M3.precNK3 (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))).n
      (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))).infExp m ≤ N') :
    Risch.AlgC.M3.precPK3 (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i)))
      (supportNK3 F (Risch.AlgC.M3.resField3 inp i) (inp.C.baseChange (NF (Risch.AlgC.M3.resField3 inp i))) (resDivNF3 F Unit inp i).2.1
        N') m = true := by
  obtain ⟨T, -, -, hT, -, hn2, -⟩ := kumSqf_data hS.1
  rw [resDivNF3_unit]
  have hn : (inp.C.baseChange (NF (resField3 inp i))).n = inp.C.n := rfl
  rw [hn, infExp_bc] at hN'
  have hNinf := le_trans (le_max_right _ _) hN'
  have hNfin := le_trans (le_max_left _ _) hN'
  generalize hM : maxAbsFin m = M
  have hNe : (inp.C.n + 1) * (M + 2) ≤ N' := by rw [← hM]; exact hNfin
  have hN2 : 2 ≤ N' := by nlinarith
  unfold precPK3
  dsimp only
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
  · rw [hn, infExp_bc]
    refine supportNK3_inf_prec3 F inp i hS m N' hNinf _ ?_
    refine le_trans (sub_le_sub_right (infReadK'_le _ _ _ _ _ (by omega)) _) ?_
    have := abs_minInf_le m
    linarith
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
  have hinfEq : (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNFU3' F inp i).2.1 N').inf =
      Risch.GC.K.repFibre (resDivNFU3' F inp i).2.1.inf
        (some ((b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) (zAt3 inp.C N') pXK).map Prod.fst)) := by
    show rebuildInfK3 _ _ _ _ _ = _
    rw [rebuildInfK3_eq F inp i N', sepFK_zAt3 F inp i N', Risch.GC.K.repFibre, resDivNFU3'_inf F inp i]
  have hfins : (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNFU3' F inp i).2.1 N').fins =
      (resDivNFU3' F inp i).2.1.fins.map (fun fw => rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N') :=
    rfl
  have heq : supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNFU3' F inp i).2.1 N' =
      Risch.GC.K.repS (resDivNFU3' F inp i).2.1 ⟨(resDivNFU3' F inp i).2.1.fins.map (fun fw =>
        some (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N').places),
        some ((b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) (zAt3 inp.C N') pXK).map Prod.fst)⟩ := by
    have h1 := map_eq_repS (resDivNFU3' F inp i).2.1 (fun fw =>
      rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N') fun fw h =>
        ⟨(hfacts fw h).1, (hfacts fw h).2.1⟩
    have h1f := congrArg Risch.GC.K.WSuppK.fins h1
    simp only [Risch.GC.K.repS] at h1f ⊢
    rw [← hinfEq, ← h1f, ← hfins]
  have hlenI : (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNFU3' F inp i).2.1 N').inf.places.length =
      (resDivNFU3' F inp i).2.1.inf.places.length := by
    rw [hinfEq, Risch.GC.K.repFibre]; exact rebuildInf3_length F inp i N'
  have hr : Risch.GC.K.SuppFacts S (inp.C.baseChange (NF (resField3 inp i))) (OrderBasis.bc (powB inp.C.n))
      (MaxCert.bc (mcPow inp.C)) (OrderBasis.bc (biInf inp.C)) (MaxCert.bc (mcInf inp.C))
      (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i))) (resDivNFU3' F inp i).2.1 N') := by
    refine ⟨hsN.fin, hsN.span, hsN.inf, ?_, ?_, ?_, ?_⟩
    · intro fw' hfw'
      rw [hfins] at hfw'
      obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hfw'
      exact (hfacts fw hfw).2.2.2
    · show Risch.GC.K.checkFibreK S _ _ (rebuildInfK3 _ _ _ _ _) = true
      rw [rebuildInfK3_eq F inp i N', ← checkFibreK_unit (F (resField3 inp i)).toIrrCert S]
      exact checkFibreK_rebuildInf3 F inp i hS N'
    · show (rebuildInfK3 _ _ _ _ _).π = _
      rw [rebuildInfK3_eq F inp i N']
    · intro a b ha hb hab
      rw [heq] at ha hb ⊢
      have e : ∀ c, ((Risch.GC.K.repS (resDivNFU3' F inp i).2.1 ⟨(resDivNFU3' F inp i).2.1.fins.map (fun fw =>
          some (rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N').places),
            some ((b2_H (F (resField3 inp i)).toIrrCert (F (resField3 inp i)) (zAt3 inp.C N') pXK).map Prod.fst)⟩).fins[c]?.map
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
  · have hm1 : Risch.GC.K.checkMults (supportNK3 F (resField3 inp i) (inp.C.baseChange (NF (resField3 inp i)))
        (resDivNFU3' F inp i).2.1 N') m = Risch.GC.K.checkMults ⟨(resDivNFU3' F inp i).2.1.fins.map (fun fw =>
          rebuildK (resField3 inp i) F (inp.C.baseChange (NF (resField3 inp i))) fw N'), (resDivNFU3' F inp i).2.1.inf⟩ m := by
      unfold Risch.GC.K.checkMults
      rw [hlenI]; rfl
    rw [hm1]
    exact checkMults_map _ _ (fun fw h => (hfacts fw h).2.2.1) m
  · rw [heq]
    exact Risch.GC.K.wdivFun_repS_of _ _ _ _ _ _ m hsN (heq ▸ hr)
end Risch.AlgC.M2
end
