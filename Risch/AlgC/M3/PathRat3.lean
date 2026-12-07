import Risch.AlgC.M3.PathZero3
import Risch.AlgC.M3.TorTexts3
import Risch.AlgC.M3.OrdComplete3
import Risch.AlgC.M3.OrdSound3
import Risch.AlgC.M3.CheckNF3
import Risch.AlgC.M2.RB.RBNotElemAux
import Risch.AlgC.M3.Fibre3
import Risch.AlgC.M3.SupportNK3
import Risch.AlgC.M3.TorA3
import Risch.AlgC.M3.PrinDesc3
import Risch.AlgC.M3.TragerSuper3
import Risch.AlgC.M2.RB.RatTail
import Risch.AlgC.M3.DescQ3
import Risch.AlgC.M1.Transfer

/-!
# ADR 0060 S6a: the rational path (`ratBranch3`, M3-D44)

* `primeQ3_ok`: `primeQ3`'s prime passes its test (`Nat.find_spec`).
* `ratQ3_ctx`: at that prime, the K-level data `ordRedK3` reads over `ℚ` (`Rp p`, `algebraMap ℚ ℚ_[p]`): the checked
  support, `m₁ = divMults g m` shaped and of degree `0`, `HintK`/`SepRedK` (`hint_sepRed_of_checkNF_K`) and
  `HintInfK` (`hintInfK_of_checkNF3`) from `checkQ3`.
* `ratBranch3_ne_refused`: totality (`ordRedK_complete3_core` within `ordFuel3`).
-/

namespace Risch.AlgC.M3

open Risch Risch.GC Risch.GCInt Risch.G5 Polynomial CompPoly Risch.AlgC.M1 Risch.AlgC.M2
open scoped Differential Risch

/-- `primeQ3`'s prime passes `primeOKQB3` at the base point, or `primeOKQA3` without one. -/
lemma primeQ3_ok (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) (fins : List FibreW) :
    (∃ x₀ y₀, basePt3 C = some (x₀, y₀) ∧
      primeOKQB3 C.n ⟨fins, fibreInfOf3 C⟩ f (gwOf f) x₀ y₀ (primeQ3 C h f hf fins) = true) ∨
    primeOKQA3 C.n ⟨fins, fibreInfOf3 C⟩ f (gwOf f) (x0A3 C f (exists_nonWeierA3 C h f hf))
      (primeQ3 C h f hf fins) = true := by
  unfold primeQ3
  split
  · rename_i x₀ y₀ hA
    exact Or.inl ⟨x₀, y₀, hA, Nat.find_spec (p := fun i => primeOKQB3 C.n ⟨fins, fibreInfOf3 C⟩ f (gwOf f) x₀ y₀
      (0 + 1 + i) = true) _⟩
  · exact Or.inr (Nat.find_spec (p := fun i => primeOKQA3 C.n ⟨fins, fibreInfOf3 C⟩ f (gwOf f)
      (x0A3 C f (exists_nonWeierA3 C h f hf)) (0 + 1 + i) = true) _)

/-- `primeQ3`'s prime has good reduction and passes `checkQ3`. -/
lemma primeQ3_good (C : Curve) (h : kumSqf C = true) (f : PQ) (hf : superF C = some f) (fins : List FibreW) :
    goodRed5 (primeQ3 C h f hf fins) C.n f (gwOf f) = true ∧
      checkQ3 C.n ⟨fins, fibreInfOf3 C⟩ f (primeQ3 C h f hf fins) = true := by
  rcases primeQ3_ok C h f hf fins with ⟨x₀, y₀, -, hok⟩ | hok
  · simp only [primeOKQB3, primeOKB3, Bool.and_eq_true] at hok
    exact ⟨hok.1.1.1.1, hok.2⟩
  · simp only [primeOKQA3, primeOKA3, Bool.and_eq_true] at hok
    exact ⟨hok.1.1.1.1, hok.2⟩

/-- The K-level data at `ℚ` that `ordRedK3` reads on the rational path. -/
lemma ratQ3_ctx (C : Curve) [Fact (Irreducible C.toPolyK)] (f : PQ) (hf : superF C = some f)
    (s : WSupp) (hs : checkSuppP3 C s = true) (m : Mults) (hm : checkMults s m = true) (hdeg : degW s m = 0)
    (p : ℕ) [Fact p.Prime] (hp5 : goodRed5 p C.n f (gwOf f) = true) (hck : checkQ3 C.n s f p = true) :
    Risch.GC.K.SuppFacts Risch.GC.K.irrQZ C (powB C.n) (mcPow C) (biInf C) (mcInf C) (Risch.GC.K.WSupp.toK s) ∧
    Risch.GC.K.goodRed5K (Risch.K0.G5C.Rp p) C.n f ⟨(gwOf f).s, (gwOf f).t⟩ = true ∧
    Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK s) (divMults (scaleOf m) m) = true ∧
    degWK (Risch.GC.K.WSupp.toK s) (divMults (scaleOf m) m) = 0 ∧
    HintK (Risch.K0.G5C.Rp p) (Risch.GC.K.WSupp.toK s) ∧
    HintInfK (Risch.K0.G5C.Rp p) C (Risch.GC.K.WSupp.toK s) ∧
    SepRedK (Risch.K0.G5C.Rp p) (algebraMap ℚ ℚ_[p]) (Risch.GC.K.WSupp.toK s) f := by
  have hsQ := Risch.GC.suppFacts_toK C (checkSuppP3_facts hs)
  have hp5Q : Risch.GC.K.goodRed5K (Risch.K0.G5C.Rp p) C.n f ⟨(gwOf f).s, (gwOf f).t⟩ = true :=
    (Risch.K0.G5C.goodRed5K_eq C.n f (gwOf f)).trans hp5
  have hmQ : Risch.GC.K.checkMults (Risch.GC.K.WSupp.toK s) m = true :=
    (Risch.GC.K.checkMults_toK s m).trans hm
  have hdegQ : degWK (Risch.GC.K.WSupp.toK s) m = 0 := by
    rw [← hdeg]
    simp only [degWK, Risch.GC.K.degEK, degW, degE, Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK,
      List.zip_map_left, List.flatMap_map, List.map_map, Function.comp_def, Risch.GC.K.PlaceW.toK]
    congr 2
    · refine List.flatMap_congr fun fm _ => ?_
      simp only [Prod.map_fst, Prod.map_snd, id, Risch.GC.K.FibreW.toK, List.zip_map_left, List.map_map,
        Function.comp_def, Prod.map, Risch.GC.K.PlaceW.toK]
  have hσ := Risch.K0.G5C.realizes_alg (p := p)
  haveI : Fact (Risch.K0.G5C.Rp p).p.Prime := ‹Fact p.Prime›
  obtain ⟨hint, hsep⟩ := hint_sepRed_of_checkNF_K Risch.GC.K.irrQZ C f hf _ _ _ _ _ _ hsQ (Risch.K0.G5C.Rp p)
    (algebraMap ℚ ℚ_[p]) hσ hp5Q (checkNF_of_checkNF3 _ _ _ _ hck)
  exact ⟨hsQ, hp5Q, checkMults_divMults _ _ _ hmQ, degWK_divMults _ _ hdegQ, hint,
    hintInfK_of_checkNF3 _ C _ f hf hck, hsep⟩

lemma resDivOf3_eta (F : FactorDeliverable) (J : AlgInput) :
    (resDivOf3 F J).2.1 = ⟨(resDivOf3 F J).2.1.fins, fibreInfOf3 J.C⟩ := rfl

/-- **The rational path is total** (rational residues: `ordRedK3` answers within `ordFuel3`). -/
theorem ratBranch3_ne_refused {inp J : AlgInput} (hS : S1K J) (hlen : J.num.length ≤ J.C.n)
    (h : kumSqf J.C = true) (why : AlgRefuse) : ratBranch3 inp J h ≠ .refused why := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ h)⟩
  obtain ⟨-, hs, hm, hdeg, -⟩ := resDiv_spec3 F2 hS hlen
  unfold ratBranch3
  split
  · rename_i hf
    obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf h
    rw [hf] at hT; cases hT
  · rename_i f hf
    simp only
    obtain ⟨hp5, hck⟩ := primeQ3_good J.C h f hf (resDivOf3 F2 J).2.1.fins
    rw [← resDivOf3_eta] at hck
    haveI : Fact (primeQ3 J.C h f hf (resDivOf3 F2 J).2.1.fins).Prime := ⟨prime_of_goodRed5 hp5⟩
    obtain ⟨hsQ, hp5Q, hmQ, hdegQ, hint, hinf, hsep⟩ := ratQ3_ctx J.C f hf _ hs _ hm hdeg _ hp5 hck
    have hdeg1 : 1 ≤ f.natDegree := by obtain ⟨-, -, hd2⟩ := M2.kumSqf_shape h hf; omega
    obtain ⟨N, hN⟩ := ordRedK_complete3_core _ (Risch.K0.G5C.realizes_alg) J.C f hf hdeg1 _ hp5Q _ _ _ _ _ hsQ _
      hmQ hdegQ hint hinf hsep (ordFuel3 (primeQ3 J.C h f hf (resDivOf3 F2 J).2.1.fins) J.C.n f.natDegree) le_rfl
    rw [hN]
    simp only
    split
    · simp
    · unfold ratTail3; exact solveRest3_ne_refused why

/-- The rational path's support at precision `N′`: the finite fibres rebuilt (`supportN`) and the fibre at infinity
`fibreInfAt3 C N′`. -/
def suppQ3 (F : FactorDeliverable) (C : Curve) (s : WSupp) (N' : ℕ) : WSupp :=
  ⟨(supportN F C s N').fins, fibreInfAt3 C N'⟩

/-- **The rebuilt support** passes `checkSuppP3` and reads the same divisors (M1's `wdivFun_fibreOfN` on K1, with
the fibre at infinity at `N′`). -/
theorem suppQ3_facts (F : FactorDeliverable) (C : Curve) [Fact (Irreducible C.toPolyK)] (hk : kumSqf C = true)
    (s : WSupp) (hs : checkSuppP3 C s = true) (hfib : ∀ fw ∈ s.fins, fw = fibreOf F C fw.π)
    (hinf : s.inf = fibreInfOf3 C) (N' : ℕ) (hN : 2 ≤ N') :
    checkSuppP3 C (suppQ3 F C s N') = true ∧ (∀ m, checkMults (suppQ3 F C s N') m = checkMults s m) ∧
      ∀ m, wdivFun C (suppQ3 F C s N') m = wdivFun C s m := by
  classical
  have hF := checkSuppP3_facts hs
  obtain ⟨T0, hT0, -⟩ := squarefree_of_kumSqf hk
  obtain ⟨hn2, -, -⟩ := M2.kumSqf_shape hk hT0
  have hpi : ∀ fw ∈ s.fins, fw.π.leadingCoeff = 1 ∧ Irreducible (CPolynomial.toPoly fw.π) := by
    intro fw hfw
    obtain ⟨hpl, hsum, -⟩ := checkFibre_spec (hF.fibs fw hfw)
    obtain ⟨w, hw⟩ : ∃ w, w ∈ fw.places := by
      by_contra hno
      push_neg at hno
      rw [List.eq_nil_iff_forall_not_mem.2 hno, List.map_nil, List.sum_nil] at hsum
      omega
    have pc' := placeCheck_of (hpl w hw)
    exact ⟨by rw [CPolynomial.leadingCoeff_toPoly]; exact (monic_of_checkIrrQZ pc'.πIrr).leadingCoeff,
      irreducible_of_checkIrrQZ _ _ _ pc'.πIrr⟩
  have hnew : ∀ fw ∈ s.fins, checkFibre C (powB C.n) (fibreOfN F C fw.π N') = true := fun fw hfw =>
    checkFibre_fibreOfN3 F C hk fw.π (hpi fw hfw).1 (hpi fw hfw).2 N' hN
  have hrep : ∀ fw ∈ s.fins, ∃ hlen : (fibreOfN F C fw.π N').places.length = fw.places.length,
      ∀ (k : Fin (fibreOfN F C fw.π N').places.length) (P : Ideal (OC C)),
        PlaceIs C ((fibreOfN F C fw.π N').places.get k) P ↔ PlaceIs C (fw.places.get (Fin.cast hlen k)) P := by
    intro fw hfw
    have h1 := hF.fibs fw hfw
    have h2 := hnew fw hfw
    conv at h1 => rw [hfib fw hfw]
    rw [fibreOfN_eq_rep] at h2
    have := rep_placeIs_of (powB C.n) (mcPow C) hF.fin (fibreOf F C fw.π) _ h1 h2
    rwa [← hfib fw hfw] at this
  have hps : (s.fins.map fun fw => fibreOfN F C fw.π N').map (·.π) = s.fins.map (·.π) := by
    rw [List.map_map]; exact List.map_congr_left fun fw _ => fibreOfN_π F C fw.π N'
  have hlenI : (fibreInfAt3 C N').places.length = s.inf.places.length := by
    rw [hinf]; simp [fibreInfAt3, fibreInfOf3]
  have hlenp : ∀ fw ∈ s.fins, (fibreOfN F C fw.π N').places.length = fw.places.length :=
    fun fw hfw => (hrep fw hfw).1
  refine ⟨?_, fun m => ?_, fun m => ?_⟩
  · have hall : (s.fins.map fun fw => fibreOfN F C fw.π N').all (checkFibre C (powB C.n)) = true := by
      rw [List.all_eq_true]; intro fw' hfw'
      obtain ⟨fw, hfw, rfl⟩ := List.mem_map.1 hfw'
      exact hnew fw hfw
    have hs' := hs
    unfold checkSuppP3 at hs' ⊢
    simp only [Bool.and_eq_true] at hs' ⊢
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, -⟩, -⟩, -⟩, h7⟩ := hs'
    exact ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, hall⟩, checkFibre_fibreInfAt3 C hk N'⟩, rfl⟩, by
      simp only [suppQ3, supportN] at h7 ⊢; rw [hps]; exact h7⟩
  · unfold checkMults
    simp only [suppQ3, supportN, List.length_map, hlenI]
    rw [zip_map_left', List.all_map]
    congr 2
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro hh p hp
      have := hh p hp
      simp only [Function.comp_apply, hlenp p.1 (List.of_mem_zip hp).1] at this
      exact this
    · intro hh p hp
      simp only [Function.comp_apply, hlenp p.1 (List.of_mem_zip hp).1]
      exact hh p hp
  · funext P
    cases P with
    | inr w =>
      simp only [wdivFun, suppQ3]
      rw [hinf]
      congr 1
      have hl0 : (fibreInfAt3 C N').places.length = (fibreInfAt3 C 0).places.length := by simp [fibreInfAt3]
      rw [fibreInfOf3_eq_At]
      apply List.ext_getElem
      · simp [hl0]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_zip]
        have hi' : i < (fibreInfAt3 C N').places.length := by simp at h1; omega
        have hi0 : i < (fibreInfAt3 C 0).places.length := by omega
        obtain ⟨w', -, -, -, hu', -⟩ := val_bridge_inf_of C (biInf C) (mcInf C) hF.inf (fibreInfAt3 C N') rfl
          (checkFibre_fibreInfAt3 C hk N') ⟨i, hi'⟩
        obtain ⟨w0, -, -, -, hu0, -⟩ := val_bridge_inf_of C (biInf C) (mcInf C) hF.inf (fibreInfAt3 C 0) rfl
          (checkFibre_fibreInfAt3 C hk 0) ⟨i, hi0⟩
        simp only [List.get_eq_getElem] at hu' hu0
        have hw' : PlaceIs C.atInf (fibreInfAt3 C N').places[i] w'.1.asIdeal := (hu' w').2 rfl
        have he : w' = w0 := (hu0 w').1 (placeIs_At_mono hk (Nat.zero_le N') i hi0 hi' _ hw')
        have hiff : PlaceIs C.atInf (fibreInfAt3 C N').places[i] w.1.asIdeal ↔
            PlaceIs C.atInf (fibreInfAt3 C 0).places[i] w.1.asIdeal := by
          rw [hu' w, hu0 w, he]
        rw [if_congr hiff rfl rfl]
    | inl v =>
      simp only [wdivFun, suppQ3, supportN]
      rw [zip_map_left', List.flatMap_map, List.map_flatMap, List.map_flatMap]
      congr 1
      refine List.flatMap_congr fun p hp => ?_
      obtain ⟨hlen, hiff⟩ := hrep p.1 (List.of_mem_zip hp).1
      apply List.ext_getElem
      · simp [hlen]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_zip]
        have hi : i < (fibreOfN F C p.1.π N').places.length := by simp at h1; omega
        have := hiff ⟨i, hi⟩ v.asIdeal
        simp only [List.get_eq_getElem, Fin.val_cast] at this
        rw [if_congr this rfl rfl]

/-- **`precP3` on the rebuilt support** at a precision `N′ ≥ precNK3 n E m` (M2-S11Ka's argument over ℚ: the finite
fibres as `precP_supportN`, the places at infinity as `supportNK3_inf_prec3`). -/
theorem precP3_suppQ3 (F : FactorDeliverable) (C : Curve) (hk : kumSqf C = true) (s : WSupp) (m : Mults) (N' : ℕ)
    (hN' : precNK3 C.n C.infExp m ≤ N') : precP3 C (suppQ3 F C s N') m = true := by
  obtain ⟨hn2, hDn, he1, heg, -⟩ := inf3_ctx hk
  have hNinf := le_trans (le_max_right _ _) hN'
  have hNfin := le_trans (le_max_left _ _) hN'
  generalize hM : maxAbsFin m = M
  have hNe : (C.n + 1) * (M + 2) ≤ N' := by rw [← hM]; exact hNfin
  have hN2 : 2 ≤ N' := by nlinarith
  unfold precP3
  dsimp only
  rw [Bool.and_eq_true]
  constructor
  · unfold precPFin
    rw [List.all_eq_true]
    rintro ⟨fw', ds⟩ hfd
    have hds : ds ∈ m.fin := (List.of_mem_zip hfd).2
    have hfw' := (List.of_mem_zip hfd).1
    obtain ⟨fw, -, rfl⟩ := List.mem_map.1 hfw'
    have hdM : ∀ d ∈ ds, d.natAbs ≤ M := fun d hd => hM ▸ natAbs_le_maxAbsFin m ds hds d hd
    have hcl := clearExp_le_abs (fibreOfN F C fw.π N') ds M hdM
    rw [List.all_eq_true]
    rintro ⟨w, d⟩ hwd
    have hw := (List.of_mem_zip hwd).1
    have hd := hdM d (List.of_mem_zip hwd).2
    obtain ⟨hlen, he⟩ := fibreOfN_prec_of F C (by rw [← hDn]; exact hn2) fw.π N' hN2 w hw
    simp only [decide_eq_true_eq]
    rw [hlen]
    generalize clearExp (fibreOfN F C fw.π N') ds = c at hcl ⊢
    have h1 : c * w.e ≤ (M + 1) * C.n := Nat.mul_le_mul hcl he
    have h2 : (M + 1) * C.n + C.n ≤ N' := by nlinarith
    refine ⟨?_, by nlinarith⟩
    have h3 : (d : ℤ) ≤ M := by have := Int.le_natAbs (a := d); omega
    have h4 : ((c * w.e : ℕ) : ℤ) ≤ ((M + 1) * C.n : ℕ) := by exact_mod_cast h1
    have h6 : ((M : ℤ) + 1) * C.n + M + 1 ≤ (N' : ℤ) := by
      have : (((C.n + 1) * (M + 2) : ℕ) : ℤ) ≤ (N' : ℤ) := by exact_mod_cast hNe
      push_cast at this; nlinarith
    push_cast at h4 ⊢
    nlinarith
  · have hg1 : 0 < (infData3 C).g := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at heg; omega)
    have hen : (infData3 C).e ≤ C.n := by rw [← hDn, ← heg]; exact Nat.le_mul_of_pos_right _ hg1
    rw [List.all_eq_true]
    rintro ⟨w, mw⟩ hwm
    have hw := (List.of_mem_zip hwm).1
    have hmw := natAbs_le_maxAbsInf m mw (List.of_mem_zip hwm).2
    obtain ⟨he, hys⟩ := fibreInfAt3_place (C := C) (P := N') hw
    simp only [decide_eq_true_eq, hys, he]
    set A := maxAbsInf m
    set E := C.infExp
    set dδ := (piPow ((suppQ3 F C s N').fins.map (·.π))
      (((suppQ3 F C s N').fins.zip m.fin).map fun fd => clearExp fd.1 fd.2)).natDegree
    have hKd : infReadK' C.n ((superF C).getD 0).natDegree E dδ (minInf m.inf) - dδ ≤ A + E * (C.n - 1 : ℕ) := by
      refine le_trans (sub_le_sub_right (infReadK'_le _ _ _ _ _ (by omega)) _) ?_
      have := abs_minInf_le m
      linarith
    generalize infReadK' C.n ((superF C).getD 0).natDegree E dδ (minInf m.inf) - dδ = Kd at hKd ⊢
    have hNle : (N' : ℤ) ≤ (max (infN3 (infData3 C)) N' : ℕ) := by exact_mod_cast le_max_right _ _
    have hmwZ : mw ≤ (A : ℤ) := by have := Int.le_natAbs (a := mw); omega
    have hKd' : ((infData3 C).e : ℤ) * Kd ≤ C.n * (A + E * C.n) := by
      by_cases hK : Kd ≤ 0
      · have : ((infData3 C).e : ℤ) * Kd ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hK
        have : (0 : ℤ) ≤ C.n * (A + E * C.n) := by positivity
        linarith
      · push Not at hK
        have h1 : Kd ≤ (A : ℤ) + E * C.n := by
          have : ((C.n - 1 : ℕ) : ℤ) ≤ C.n := by exact_mod_cast Nat.sub_le _ _
          nlinarith [(Nat.cast_nonneg E : (0 : ℤ) ≤ E)]
        calc ((infData3 C).e : ℤ) * Kd ≤ C.n * Kd :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hen) hK.le
          _ ≤ C.n * (A + E * C.n) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hN'Z : ((C.n * (A + E * C.n) + A + 1 : ℕ) : ℤ) ≤ N' := by exact_mod_cast hNinf
    push_cast at hN'Z
    linarith

lemma degWK_toK3 (s : WSupp) (m : Mults) : degWK (Risch.GC.K.WSupp.toK s) m = degW s m := by
  simp only [degWK, Risch.GC.K.degEK, degW, degE, Risch.GC.K.WSupp.toK, Risch.GC.K.FibreW.toK,
    List.zip_map_left, List.flatMap_map, List.map_map, Function.comp_def]
  congr 2
  · refine List.flatMap_congr fun fm _ => ?_
    simp only [id, Risch.GC.K.FibreW.toK, List.zip_map_left, List.map_map, Function.comp_def, Prod.map,
      Risch.GC.K.PlaceW.toK]

/-- `principal_descent3` without its degree hypothesis (its proof does not read it). -/
theorem principal_descent3' {inp : AlgInput} (hS : kumSqf inp.C = true) [Fact (Irreducible inp.C.toPolyK)]
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (D : Divisor inp.C) (u : L) (hu : u ≠ 0)
    (hord : ∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e → (q.φ u).order = (e : ℤ) * D P)
    (hunseen : ∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) → (q.φ u).order = 0) :
    ∃ a : FF inp.C, PrincipalRel inp.C D 0 a := by
  classical
  have hC := Risch.AlgC.M3.baseChange_rat inp.C
  have : Fact (Irreducible (inp.C.baseChange ℚ).toPolyK) := ⟨by rw [hC]; exact Fact.out⟩
  have hx : embRK ℚ R (algebraMap ℚ Ck) (xF (inp.C.baseChange ℚ)) = embR R (xF inp.C) := by
    rw [Risch.GC.K.xF_eq_algebraMap, embRK_poly, embR_x, eval₂_X]
  have hy : embRK ℚ R (algebraMap ℚ Ck) (yF (inp.C.baseChange ℚ)) = embR R (yF inp.C) := by
    rw [embRK_y, embR_y]
  have H := Risch.AlgC.M3.descent_transport hC (embRK ℚ R (algebraMap ℚ Ck)) (embR R) hx hy
    (fun D u hu hord hun => principal_descentK_core3 hS ℚ Ck L R (algebraMap ℚ Ck) D u hu hord hun)
  obtain ⟨a, ha⟩ := H D u hu (fun q P e hD => hord q P e (by
    rw [Risch.K0.Wrap.placeVal_eq] at hD; exact hD)) hunseen
  exact ⟨a, (Risch.K0.Wrap.PrincipalRel_iff inp.C D 0 a).1 ha⟩

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **The rational path's `prinOf3`-`none` answer holds** (M1's `notElem_prinNone` on K1): an elementary integral
makes the scaled residue divisor `D₁` torsion (`trager_super3`, `principal_descent3'`), hence `N·D₁` principal at the
reduction's `N` (`torsion_iff_red_b3`/`_a3`), so `prinOf3` would answer (`prinOf_spec3`). -/
theorem notElem_prinNone3 {J : AlgInput} (hS : S1K J) (hlen : J.num.length ≤ J.C.n) (h : kumSqf J.C = true)
    (f : PQ) (hf : superF J.C = some f) (N : ℕ)
    (hN : ordRedK3 (Risch.K0.G5C.Rp (primeQ3 J.C h f hf (resDivOf3 F2 J).2.1.fins)) J.C
      (Risch.GC.K.WSupp.toK (resDivOf3 F2 J).2.1) (divMults (scaleOf (resDivOf3 F2 J).2.2) (resDivOf3 F2 J).2.2)
      (ordFuel3 (primeQ3 J.C h f hf (resDivOf3 F2 J).2.1.fins) J.C.n f.natDegree) = some N)
    (hnone : prinOf3 J.C (suppQ3 F2 J.C (resDivOf3 F2 J).2.1 (precNK3 J.C.n J.C.infExp
      (Mults.smul N (divMults (scaleOf (resDivOf3 F2 J).2.2) (resDivOf3 F2 J).2.2))))
      (Mults.smul N (divMults (scaleOf (resDivOf3 F2 J).2.2) (resDivOf3 F2 J).2.2)) = none)
    (R : AlgReal J Ck L) : ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  classical
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ h)⟩
  obtain ⟨hm1, hs, hm, hdeg, hres⟩ := resDiv_spec3 F2 hS hlen
  set rd := resDivOf3 F2 J with hrd
  set g := scaleOf rd.2.2 with hg
  set m₁ := divMults g rd.2.2 with hm₁def
  set p := primeQ3 J.C h f hf rd.2.1.fins with hp
  obtain ⟨hp5, hck⟩ := primeQ3_good J.C h f hf rd.2.1.fins
  rw [← resDivOf3_eta] at hck
  haveI : Fact p.Prime := ⟨prime_of_goodRed5 hp5⟩
  obtain ⟨hsQ, hp5Q, hmQ, hdegQ, hint, hinf, hsep⟩ := ratQ3_ctx J.C f hf _ hs _ hm hdeg _ hp5 hck
  have hdeg1 : 1 ≤ f.natDegree := by obtain ⟨-, -, hd2⟩ := M2.kumSqf_shape h hf; omega
  have hm₁ : checkMults rd.2.1 m₁ = true := (Risch.GC.K.checkMults_toK _ _).symm.trans hmQ
  have hdeg₁ : degW rd.2.1 m₁ = 0 := (degWK_toK3 _ _).symm.trans hdegQ
  obtain ⟨D, hD⟩ := wdiv_exists_of J.C (powB J.C.n) (mcPow J.C) (biInf J.C) (mcInf J.C) rd.2.1 m₁
    (checkSuppP3_facts hs) hm₁
  have hDQ : ⇑D = Risch.GC.K.wdivFun J.C (Risch.GC.K.WSupp.toK rd.2.1) m₁ := by
    rw [Risch.K0.Wrap.wdivFun_eq]; exact hD
  obtain ⟨hN1, hred⟩ := ordRedK_sound3_core _ Risch.K0.G5C.realizes_alg J.C f hf hdeg1 _ hp5Q _ _ _ _ _ hsQ _
    hmQ hdegQ hint hinf hsep _ N hN D hDQ
  have hredQ : LinEqK3 J.C.n (redPoly (p := p) (CPolynomial.toPoly f)) (N • redDiv3 (p := p) J.C f D) 0 := by
    have := hred
    erw [Risch.K0.G5C.redPolyσ_eq (p := p), Risch.AlgC.M3.redDivσ3_eq (p := p)] at this
    exact this
  have hgw := gwOf_bezout3 h hf
  -- an elementary integral makes `D` torsion
  intro hel
  have hel' : HasElementaryIntegralAnyConstants L (R.gVal - g0Val R) :=
    (M1.elementary_iff_upper3 h hS.1.2 Ck L R).1 hel
  obtain ⟨m', u, hm', hu, hord⟩ := M1.trager_super3 hS hlen Ck L R hel'
  have hφpow : ∀ q : DPlace Ck L, (q.φ (u ^ rd.1)).order = (rd.1 : ℤ) * (q.φ u).order := fun q => by
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]
  have hscale : ∀ P, wdivFun J.C rd.2.1 rd.2.2 P = (g : ℤ) * D P := fun P => by
    rw [congrFun hD P, ← wdivFun_scaleM, hg, hm₁def, scaleM_divMults]
  have hord' : ∀ (q : DPlace Ck L) (P : Place J.C) (e : ℕ), DOver R q P e →
      (q.φ (u ^ rd.1)).order = (e : ℤ) * (((m' * g : ℕ) : ℤ) • D) P := by
    intro q P e he
    have h1 := hres Ck L R q P e he
    have h2 := hord q
    rw [hφpow, Finsupp.smul_apply, smul_eq_mul]
    have h3 : (((rd.1 : ℤ) * (q.φ u).order : ℤ) : Ck) = (((e : ℤ) * (((m' * g : ℕ) : ℤ) * D P) : ℤ) : Ck) := by
      have hsc : ((wdivFun J.C rd.2.1 rd.2.2 P : ℤ) : Ck) = (g : Ck) * (D P : Ck) := by exact_mod_cast hscale P
      push_cast
      rw [h2]
      linear_combination (m' : Ck) * h1 + ((m' : Ck) * e) * hsc
    exact_mod_cast h3
  have hunseen' : ∀ q : DPlace Ck L, (∀ a : FF J.C, a ≠ 0 → (q.φ (embR R a)).order = 0) →
      (q.φ (u ^ rd.1)).order = 0 := by
    intro q hq
    have h2 := hord q
    rw [res_unseen₀ R q hq, mul_zero] at h2
    rw [hφpow, Int.cast_eq_zero.1 h2, mul_zero]
  obtain ⟨a, ha⟩ := principal_descent3' h R _ (u ^ rd.1) (pow_ne_zero _ hu) hord' hunseen'
  rw [natCast_zsmul] at ha
  have hk1 : 1 ≤ m' * g := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (scaleOf_pos _).ne')
  have htor : ∃ k : ℕ, 1 ≤ k ∧ ∃ a, PrincipalRel J.C (k • D) 0 a := ⟨m' * g, hk1, a, ha⟩
  obtain ⟨b, hb⟩ : ∃ b, PrincipalRel J.C (N • D) 0 b := by
    rcases primeQ3_ok J.C h f hf rd.2.1.fins with ⟨x₀, y₀, hA, hok⟩ | hok
    · simp only [primeOKQB3, primeOKB3, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
      obtain ⟨⟨⟨⟨-, hx⟩, hy⟩, hL⟩, -⟩ := hok
      exact (M1.torsion_iff_red_b3 J.C h f hf (gwOf f) hgw x₀ y₀ hA p hp5 hx hy
        (fun d hd1 hdg => ⟨(taylorInv3 J.C.n f x₀ y₀).take d, by
          have := hL (d - 1) (by omega); rwa [show d - 1 + 1 = d by omega] at this⟩)
        rd.2.1 hs m₁ hm₁ hdeg₁ D hD N hN1 hredQ).2 htor
    · simp only [primeOKQA3, primeOKA3, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok
      obtain ⟨⟨⟨⟨-, ha0⟩, hpw⟩, hL⟩, -⟩ := hok
      have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      exact (M2.torsion_iff_red_a3 J.C h f hf (gwOf f) hgw _ p hp5 ha0 ((powResMod_iff p J.C.n _).1 hpw)
        (fun d hd1 hdg => ⟨(taylorInv3 J.C.n f _ 1).take d, by
          have := hL (d - 1) (by omega); rwa [show d - 1 + 1 = d by omega] at this⟩)
        rd.2.1 hs m₁ hm₁ hdeg₁ D hD N hN1 hredQ).2 htor
  -- so `prinOf3` answers
  have hN2 : 2 ≤ precNK3 J.C.n J.C.infExp (Mults.smul N m₁) := by
    refine le_trans ?_ (le_max_left (M2.precNK J.C.n (Mults.smul N m₁)) _)
    show 2 ≤ precN J.C.n (Mults.smul N m₁); unfold precN; nlinarith
  obtain ⟨hs', hmq, hwq⟩ := suppQ3_facts F2 J.C h rd.2.1 hs (resDivOf3_fib F2 J) rfl _ hN2
  have hsome := (M1.prinOf_spec3 J.C h _ hs' (Mults.smul N m₁) (by rw [hmq]; exact checkMults_smul _ hm₁)
    (precP3_suppQ3 F2 J.C h rd.2.1 _ _ le_rfl)).2 ⟨N • D, b, by
      funext P
      rw [hwq, wdivFun_smul, Finsupp.smul_apply, Pi.smul_apply, ← hD]
      simp, hb⟩
  rw [hnone] at hsome
  exact Bool.false_ne_true hsome

/-! ### `ratTail3`'s `integral` answers -/

/-- `FF C` carries the derivation through `AdjoinRoot`'s monic instance (as in M1's `RunLog`). -/
local instance instFactMonicM3r (C : Curve) : Fact C.toPolyK.Monic := ⟨monic_toPolyK C⟩

lemma eval_bAElt3 {inp : AlgInput} (hE : checkEis inp.C (eisOf inp.C) = true) (R : AlgReal inp Ck L) (ρ : Ck)
    (e : BElt) : R.eval ρ (bAElt inp.C.n e) = (R.toGE hE).eVal (powB inp.C.n) e := by
  have : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ hE⟩
  rw [GReal.eVal]
  simp only [AlgReal.eval, bAElt, List.length_map, List.length_range, kx_aeltPoly]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [getD_map_range (fun k => aeltPoly (lget e.c k)) [] (show k < inp.C.n from Finset.mem_range.1 hk),
    kx_aeltPoly]
  erw [(R.toGE hE).bL_powB k (Finset.mem_range.1 hk)]
  rfl

/-- **The log term in a realization** (M1's `logTerm_eval` on `checkPrinP3`). -/
theorem logTerm_eval3 {inp : AlgInput} (hk : kumSqf inp.C = true) (R : AlgReal inp Ck L) (s : WSupp)
    (hs : checkSuppP3 inp.C s = true) (mD mE : Mults) (pc : PCert) (hpc : checkPrinP3 inp.C s mD mE pc = true) :
    (R.toGE (checkEis_eisOf_kum _ hk)).eVal (powB inp.C.n) ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩ ≠ 0 ∧
      (R.toGE (checkEis_eisOf_kum _ hk)).eVal (powB inp.C.n) (ldElt inp.C.n (gcLog inp.C s) pc) =
        Differential.logDeriv ((R.toGE (checkEis_eisOf_kum _ hk)).eVal (powB inp.C.n)
          ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) := by
  have hE := checkEis_eisOf_kum _ hk
  haveI hirr : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ hE⟩
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := hirr
  set G := R.toGE hE
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  have hTd : 1 ≤ T.natDegree := by obtain ⟨-, -, hd2⟩ := M2.kumSqf_shape hk hT; omega
  have hleq : leqN inp.C.n (prodCoords inp.C.n (mcPow inp.C) pc.u pc.u')
      (lscale (piPow (s.fins.map (·.π)) pc.aexp * piPow (s.fins.map (·.π)) pc.aexp') (mcPow inp.C).one) = true := by
    unfold checkPrinP3 at hpc
    simp only [Bool.and_eq_true] at hpc
    exact hpc.1.1.2
  obtain ⟨h0, h1⟩ := ldElt_val_of (C := inp.C) (gcLog inp.C s) (checkC01_basis (checkC01_mcPow3 inp.C hk))
    (checkDeriv_derivOf_of hT hTd) (checkSuppP3_facts hs).fibs hleq
  refine ⟨?_, ?_⟩
  · rw [← G.toFF_val]; exact (map_ne_zero_iff _ G.toFF_injective).2 h0
  · have h1' : BElt.val (gin inp).C (powB inp.C.n) (ldElt inp.C.n (gcLog inp.C s) pc) =
        Differential.logDeriv (BElt.val (gin inp).C (powB inp.C.n)
          ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) := h1
    rw [← G.toFF_val, ← G.toFF_val, h1', Differential.logDeriv, Differential.logDeriv, map_div₀,
      G.toFF_deriv]

/-- The one block's conditions. -/
lemma ratTail_blocks3 {J : AlgInput} (hk : kumSqf J.C = true) (s : WSupp) (hs : checkSuppP3 J.C s = true)
    (mD mE : Mults) (pc : PCert) (hpc : checkPrinP3 J.C s mD mE pc = true) (a : ℚ) (R : AlgReal J Ck L) :
    ∀ b ∈ [(pX, [(pC a, bAElt J.C.n ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩)])],
      ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0 := by
  intro b hb ρ hρ cu hcu
  rw [List.mem_singleton] at hb
  subst hb
  rw [rootsZ_pX, Finset.mem_singleton] at hρ
  subst hρ
  rw [List.mem_singleton] at hcu
  subst hcu
  have hne : R.eval 0 (bAElt J.C.n ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) ≠ 0 := by
    rw [eval_bAElt3 (checkEis_eisOf_kum _ hk) R 0]
    exact (logTerm_eval3 hk R s hs mD mE pc hpc).1
  refine ⟨fun h0 => hne ?_, hne⟩
  rw [AlgReal.eval, h0, div_zero]

/-- `remBlocks`' denominator is nonzero on K1. -/
lemma remBlocks_d_ne3 {J : AlgInput} (hk : kumSqf J.C = true) (hd : J.den ≠ 0)
    (bs : List (PQ × List (PQ × AElt))) (R : AlgReal J Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) :
    (remBlocks J bs).d ≠ 0 := by
  have hS := supBase_of_kumSqf hk
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  rw [remBlocks]
  simp only [hT, Option.getD_some]
  rw [← List.foldl_flatMap]
  set terms : PQ × List (PQ × AElt) → List (BElt × ℚ) := fun b =>
    (factorQ b.1).flatMap fun fe => b.2.flatMap fun cu => ldTerms J.C.n T fe.1 cu with hterms
  have hts : ∀ t ∈ bs.flatMap terms, t.1.d ≠ 0 := fun t ht => by
    obtain ⟨b, hb', ht⟩ := List.mem_flatMap.1 ht
    exact (block_terms_B hS hT R b (hb b hb')).1 t ht
  obtain ⟨hq0, -⟩ := M2.ratLd2_val3 hk hd R
  have hq0' : (ratLd2 J).2 ≠ 0 := fun h => hq0 (by rw [h]; simp [AlgReal.vx, CPolynomial.toPoly_zero])
  have hgd : (gFull J).d ≠ 0 := hd
  have hstart : (bsub J.C.n (gFull J) (ratB J.C.n (ratLd2 J)) 1).d ≠ 0 := pq_mul_ne hgd hq0'
  exact (eVal_foldl_bsub_B hS R (bs.flatMap terms) hts _ hstart).1

/-- **The remainder tail's `integral` answers hold** (M2's `remTail_holds` on K1, with `solveRest3`). -/
theorem remTail_holds3 {inp : AlgInput} (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (bs : List (PQ × List (PQ × AElt)))
    (hmi : ∀ b ∈ bs, (CPolynomial.toPoly b.1).Monic ∧ Irreducible (CPolynomial.toPoly b.1))
    (R : AlgReal inp Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (a : AlgAntider2)
    (h : solveRest3 inp (remIn (red inp) (bReduce (remBlocks (red inp) bs)))
      ((ratPart2 (red inp)).2 ++ bs) = .integral a) :
    (AlgResult2.integral a : AlgResult2 inp).Holds R := by
  have hk' : kumSqf (red inp).C = true := hk
  have hd' : (red inp).den ≠ 0 := hd
  have hE := checkEis_eisOf_kum _ hk
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ hE⟩
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  set R' := R.toRed
  have hb' : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R'.kx ρ cu.2.den ≠ 0 ∧ R'.eval ρ cu.2 ≠ 0 := hb
  have hed := remBlocks_d_ne3 hk' hd' bs R' hb'
  obtain ⟨hbd, -⟩ := eVal_bReduce_E (J := red inp) hE R' (remBlocks (red inp) bs) hed
  obtain ⟨hden, l, hl, hlmi, hlbc, hval⟩ := solveRest3_holds (inp := inp)
    (J := remIn (red inp) (bReduce (remBlocks (red inp) bs))) hk hbd _ a h
    (R'.toRem (bReduce (remBlocks (red inp) bs)))
  obtain ⟨hrmi, -, hrbc, hg0⟩ := M2.ratPart2_sound3 hk' hd' R'
  have hrem := M2.gVal_remBlocks3 hk' hd' (length_red inp) bs R' hb'
  have hredu := gVal_remIn_bReduce_E (J := red inp) hE R' (remBlocks (red inp) bs) hed
  have hgr := gVal_red_of hT R (R.deg3 hk)
  refine ⟨fun b hb0 => ?_, hden, fun b hb0 => ?_, ?_⟩
  · rw [hl] at hb0
    rcases List.mem_append.1 hb0 with h1 | h1
    · exact hlmi b h1
    rcases List.mem_append.1 h1 with h2 | h2
    · exact hrmi b h2
    · exact hmi b h2
  · rw [hl] at hb0
    rcases List.mem_append.1 hb0 with h1 | h1
    · exact hlbc b h1
    rcases List.mem_append.1 h1 with h2 | h2
    · exact hrbc b h2
    · exact hb b h2
  · rw [hl, List.map_append, List.map_append, List.sum_append, List.sum_append]
    have e1 : (R'.toRem (bReduce (remBlocks (red inp) bs))).gVal =
        R'.gVal - (bs.map (blockVal R')).sum - (g0Val R' - (R'.eval 0 (ratV2 (red inp)))′) := by
      rw [hredu, hrem]
    rw [e1] at hval
    have e2 : (R'.toRem (bReduce (remBlocks (red inp) bs))).eval 0 a.v = R'.eval 0 a.v := rfl
    have e3 : l.map (blockVal (R'.toRem (bReduce (remBlocks (red inp) bs)))) = l.map (blockVal R') := rfl
    rw [e2, e3] at hval
    rw [← hgr]
    show R'.gVal = (R'.eval 0 a.v)′ + ((l.map (blockVal R')).sum +
      (((ratPart2 (red inp)).2.map (blockVal R')).sum + (bs.map (blockVal R')).sum))
    linear_combination hval + hg0

/-- The one block's value: `a · u′/u`. -/
lemma blockVal_ratTail3 {J : AlgInput} (hk : kumSqf J.C = true) (s : WSupp) (pc : PCert) (a : ℚ)
    (R : AlgReal J Ck L) :
    blockVal R (pX, [(pC a, bAElt J.C.n ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩)]) =
      algebraMap ℚ L a * Differential.logDeriv
        ((R.toGE (checkEis_eisOf_kum _ hk)).eVal (powB J.C.n) ⟨pc.u, piPow (s.fins.map (·.π)) pc.aexp⟩) := by
  have hcomp : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  rw [blockVal, rootsZ_pX, Finset.sum_singleton, List.map_singleton, List.sum_singleton,
    eval_bAElt3 (checkEis_eisOf_kum _ hk) R 0, cval_pC, ← RingHom.comp_apply, hcomp, Differential.logDeriv,
    mul_div_assoc]

/-- The residue arithmetic of the rational tail, over a plain field (`a = g/(m·N)`). -/
lemma tail_arith3 {F : Type*} [Field F] [CharZero F] {m N k g : ℕ} {w : ℤ} {r : F} (hm : m ≠ 0) (hN : N ≠ 0)
    (h1 : (m : F) * r = (k : F) * ((g : F) * (w : F))) :
    r = (algebraMap ℚ F) ((g : ℚ) / ((m : ℚ) * N)) * (((k : ℤ) * ((N : ℤ) * w) : ℤ) : F) := by
  have hm0 : (m : F) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hN0 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 hN
  push_cast
  field_simp
  linear_combination h1

/-- **The tail's remainder is residue-free** (M2's `resFree_ratTail` on K1): at every place the residue of `g − g₀` is
`a·ord u`, `a = g/(m·N)`, by `resDiv_spec3` and `prinOf3`'s certificate on a support reading `N·m₁`. -/
theorem resFree_tail3 {J : AlgInput} [Fact (Irreducible J.C.toPolyK)] (hS : S1K J) (hlen : J.num.length ≤ J.C.n)
    (s' : WSupp) (hs' : checkSuppP3 J.C s' = true) (N : ℕ) (hN : 1 ≤ N) (pc : PCert)
    (hpc : checkPrinP3 J.C s' (Mults.smul N (divMults (scaleOf (resDivOf3 F2 J).2.2) (resDivOf3 F2 J).2.2))
      (Mults.zeroOn s') pc = true)
    (hw : wdivFun J.C s' (Mults.smul N (divMults (scaleOf (resDivOf3 F2 J).2.2) (resDivOf3 F2 J).2.2)) =
      wdivFun J.C (resDivOf3 F2 J).2.1 (Mults.smul N (divMults (scaleOf (resDivOf3 F2 J).2.2) (resDivOf3 F2 J).2.2))) :
    ResidueFree (remIn J (bReduce (remBlocks J
      [(pX, [(pC ((scaleOf (resDivOf3 F2 J).2.2 : ℚ) / (((resDivOf3 F2 J).1 : ℚ) * N)),
        bAElt J.C.n ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩)])]))) := by
  have hk : kumSqf J.C = true := hS.1.1
  have hd : J.den ≠ 0 := hS.1.2
  obtain ⟨hm1, -, -, -, hres0⟩ := resDiv_spec3 F2 hS hlen
  set mD := Mults.smul N (divMults (scaleOf (resDivOf3 F2 J).2.2) (resDivOf3 F2 J).2.2) with hmD
  set a : ℚ := (scaleOf (resDivOf3 F2 J).2.2 : ℚ) / (((resDivOf3 F2 J).1 : ℚ) * N) with ha
  have hres : ∀ (Ck L : Type) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L] [Algebra Ck L]
      [CharZero L] (R : AlgReal J Ck L) (p : DPlace Ck L) (P : Place J.C) (k : ℕ), DOver R p P k →
      p.res (R.gVal - g0Val R) = algebraMap ℚ Ck a * (((k : ℤ) * wdivFun J.C s' mD P : ℤ) : Ck) := by
    intro Ck' L' _ _ _ _ _ _ _ R' p P k hDO
    have h1 := hres0 Ck' L' R' p P k hDO
    rw [hw, hmD, wdivFun_smul, Pi.smul_apply, smul_eq_mul]
    have hsc : wdivFun J.C (resDivOf3 F2 J).2.1 (resDivOf3 F2 J).2.2 P =
        (scaleOf (resDivOf3 F2 J).2.2 : ℤ) *
          wdivFun J.C (resDivOf3 F2 J).2.1 (divMults (scaleOf (resDivOf3 F2 J).2.2) (resDivOf3 F2 J).2.2) P := by
      rw [← wdivFun_scaleM, scaleM_divMults]
    rw [hsc] at h1
    push_cast at h1
    exact tail_arith3 (by omega) (by omega) h1
  have hE := checkEis_eisOf_kum _ hk
  have : Fact (Irreducible (gin J).C.toPolyK) := ‹Fact (Irreducible J.C.toPolyK)›
  obtain ⟨D, E, hD, hE', hprin⟩ := prin_sound_of J.C (powB J.C.n) (mcPow J.C) (biInf J.C) (mcInf J.C) s' mD
    (Mults.zeroOn s') pc (checkSuppP3_facts hs') (by rw [checkPrinP3_eq, Bool.and_eq_true] at hpc; exact hpc.2)
  have hEP : ∀ P, E P = 0 := fun P => by rw [hE', wdivFun_zeroOn]
  intro Ck L _ _ _ _ _ _ _ R'' p
  let R : AlgReal J Ck L := R''.ofRem
  have hb := ratTail_blocks3 hk s' hs' _ _ pc hpc a R
  have hed := remBlocks_d_ne3 hk hd _ R hb
  rw [gVal_ofRem R'', gVal_remIn_bReduce_E hE R _ hed, M2.gVal_remBlocks3 hk hd hlen _ R hb,
    List.map_singleton, List.sum_singleton, blockVal_ratTail3 hk]
  obtain ⟨aEl, haEl⟩ : ∃ x, x = aElem J.C (powB J.C.n) s' pc := ⟨_, rfl⟩
  have hUv : (R.toGE hE).eVal (powB J.C.n) ⟨pc.u, piPow (s'.fins.map (·.π)) pc.aexp⟩ = embR R aEl := by
    rw [haEl, ← toFF_eq_embR_E hE R]
    exact GReal.uVal_eq (R.toGE hE) (powB J.C.n) s' pc
  have hu0 := (logTerm_eval3 hk R s' hs' _ _ pc hpc).1
  rw [hUv] at hu0 ⊢
  rw [← haEl] at hprin
  have key : p.res (R.gVal - g0Val R) = algebraMap ℚ Ck a * ((p.φ (embR R aEl)).order : Ck) := by
    by_cases hseen : ∃ b : FF J.C, b ≠ 0 ∧ (p.φ (embR R b)).order ≠ 0
    · obtain ⟨P, k, hkP⟩ := M1.dplace_over3 hk Ck L R p hseen
      have h2 : (p.φ (embR R aEl)).order = (k : ℤ) * D P :=
        hkP.2 aEl (D P) hprin.1 (by rw [hprin.2 P, hEP, zero_sub])
      rw [hres Ck L R p P k hkP, h2, congrFun hD P]
    · push Not at hseen
      have hq : ∀ b : FF J.C, b ≠ 0 → (p.φ (embR R b)).order = 0 := hseen
      rw [res_unseen₀ R p hq, hq aEl hprin.1, Int.cast_zero, mul_zero]
  have hcomp : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L := RingHom.ext_rat _ _
  have hexp : R.gVal - algebraMap ℚ L a * Differential.logDeriv (embR R aEl) -
      (g0Val R - (R.eval 0 (ratV2 J))′) =
      (R.eval 0 (ratV2 J))′ + ((R.gVal - g0Val R) +
        algebraMap Ck L (-(algebraMap ℚ Ck a)) * ((embR R aEl)′ / embR R aEl)) := by
    rw [map_neg, ← RingHom.comp_apply, hcomp, Differential.logDeriv]
    ring
  rw [hexp, DPlace.res_add, DPlace.res_deriv, DPlace.res_add, DPlace.res_const_mul,
    p.res_logDeriv hu0, key]
  ring

/-- **The remainder tail's `notElementary` answers hold** on a residue-free remainder (M2's `remTail_notElem` on K1). -/
theorem remTail_notElem3 {inp : AlgInput} (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (bs : List (PQ × List (PQ × AElt))) (R : AlgReal inp Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hrf : ResidueFree (remIn (red inp) (bReduce (remBlocks (red inp) bs))))
    (h : solveRest3 inp (remIn (red inp) (bReduce (remBlocks (red inp) bs)))
      ((ratPart2 (red inp)).2 ++ bs) = .notElementary) :
    ¬ HasElementaryIntegralAnyConstants L R.gVal := by
  have hk' : kumSqf (red inp).C = true := hk
  have hd' : (red inp).den ≠ 0 := hd
  have hE := checkEis_eisOf_kum _ hk
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ hE⟩
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  set R' := R.toRed
  have hb' : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R'.kx ρ cu.2.den ≠ 0 ∧ R'.eval ρ cu.2 ≠ 0 := hb
  have hed := remBlocks_d_ne3 hk' hd' bs R' hb'
  obtain ⟨hbd, -⟩ := eVal_bReduce_E (J := red inp) hE R' (remBlocks (red inp) bs) hed
  set J' := remIn (red inp) (bReduce (remBlocks (red inp) bs)) with hJ'
  have hkJ : kumSqf J'.C = true := hk
  obtain ⟨lam, hl⟩ := solveRest3_notElem_incons h
  have hz := (resZero3_iff J' hkJ hbd).2 hrf
  have hne := notElem_of_incons3 hkJ hbd hz lam (by rw [hJ', red_remIn]; exact hl)
    (R'.toRem (bReduce (remBlocks (red inp) bs)))
  intro hel
  apply hne
  obtain ⟨-, -, -, hg0⟩ := M2.ratPart2_sound3 hk' hd' R'
  rw [gVal_remIn_bReduce_E (J := red inp) hE R' _ hed, M2.gVal_remBlocks3 hk' hd' (length_red inp) bs R' hb', hg0]
  have e : R'.gVal - (bs.map (blockVal R')).sum -
      ((R'.eval 0 (ratV2 (red inp)))′ + ((ratPart2 (red inp)).2.map (blockVal R')).sum -
        (R'.eval 0 (ratV2 (red inp)))′) =
      R'.gVal - (bs.map (blockVal R')).sum - ((ratPart2 (red inp)).2.map (blockVal R')).sum := by ring
  rw [e, hasElem_sub_blocks, hasElem_sub_blocks, gVal_red_of hT R (R.deg3 hk)]
  exact hel

/-- The reduction's `N` on the rational path is at least `1` (`ordRedK_sound3_core`). -/
lemma ordN_pos3 {J : AlgInput} (hS : S1K J) (hlen : J.num.length ≤ J.C.n) (h : kumSqf J.C = true)
    (f : PQ) (hf : superF J.C = some f) (N : ℕ)
    (hN : ordRedK3 (Risch.K0.G5C.Rp (primeQ3 J.C h f hf (resDivOf3 F2 J).2.1.fins)) J.C
      (Risch.GC.K.WSupp.toK (resDivOf3 F2 J).2.1) (divMults (scaleOf (resDivOf3 F2 J).2.2) (resDivOf3 F2 J).2.2)
      (ordFuel3 (primeQ3 J.C h f hf (resDivOf3 F2 J).2.1.fins) J.C.n f.natDegree) = some N) : 1 ≤ N := by
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ h)⟩
  obtain ⟨-, hs, hm, hdeg, -⟩ := resDiv_spec3 F2 hS hlen
  obtain ⟨hp5, hck⟩ := primeQ3_good J.C h f hf (resDivOf3 F2 J).2.1.fins
  rw [← resDivOf3_eta] at hck
  haveI : Fact (primeQ3 J.C h f hf (resDivOf3 F2 J).2.1.fins).Prime := ⟨prime_of_goodRed5 hp5⟩
  obtain ⟨hsQ, hp5Q, hmQ, hdegQ, hint, hinf, hsep⟩ := ratQ3_ctx J.C f hf _ hs _ hm hdeg _ hp5 hck
  have hdeg1 : 1 ≤ f.natDegree := by obtain ⟨-, -, hd2⟩ := M2.kumSqf_shape h hf; omega
  obtain ⟨D, hD⟩ := Risch.GC.K.wdiv_exists_of (S := Risch.GC.K.irrQZ) J.C _ _ _ _ _ _ hsQ hmQ
  exact (ordRedK_sound3_core _ Risch.K0.G5C.realizes_alg J.C f hf hdeg1 _ hp5Q _ _ _ _ _ hsQ _
    hmQ hdegQ hint hinf hsep _ N hN D hD).1

/-- **The rational path is sound** (`resRational3` holds: `integrateK1` answers by `ratBranch3`). -/
theorem ratBranch3_holds {inp : AlgInput} (hk : kumSqf inp.C = true) (hd : inp.den ≠ 0)
    (hrat : resRational3 (red inp) = true) (R : AlgReal inp Ck L) : (ratBranch3 inp (red inp) hk).Holds R := by
  set J := red inp with hJ
  have hkJ : kumSqf J.C = true := hk
  have hdJ : J.den ≠ 0 := hd
  have hS : S1K J := ⟨⟨hkJ, hdJ⟩, (resRational3_iff J hkJ hdJ).1 hrat⟩
  have hlen := length_red inp
  haveI : Fact (Irreducible J.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  haveI : Fact (Irreducible (gin inp).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf_kum _ hk)⟩
  obtain ⟨T, hT, -⟩ := squarefree_of_kumSqf hk
  obtain ⟨hm1, hs, hm, -, hres⟩ := resDiv_spec3 F2 hS hlen
  unfold ratBranch3
  split
  · trivial
  rename_i f hf
  simp only
  split
  · trivial
  rename_i N hN
  have hN1 := ordN_pos3 hS hlen hkJ f hf N hN
  set m₁ := divMults (scaleOf (resDivOf3 F2 J).2.2) (resDivOf3 F2 J).2.2 with hm₁def
  have hN2 : 2 ≤ precNK3 J.C.n J.C.infExp (Mults.smul N m₁) := by
    refine le_trans ?_ (le_max_left (M2.precNK J.C.n (Mults.smul N m₁)) _)
    show 2 ≤ precN J.C.n (Mults.smul N m₁); unfold precN; nlinarith
  obtain ⟨hs', -, hwq⟩ := suppQ3_facts F2 J.C hk (resDivOf3 F2 J).2.1 hs (resDivOf3_fib F2 J) rfl _ hN2
  split
  · rename_i hnone
    show ¬ HasElementaryIntegralAnyConstants L R.gVal
    rw [← gVal_red_of hT R (R.deg3 hk)]
    exact notElem_prinNone3 hS hlen hkJ f hf N hN hnone R.toRed
  rename_i pc hpc
  have hpcP := prinOf3_sound _ _ _ _ hpc
  have hb := ratTail_blocks3 hkJ _ hs' _ _ pc hpcP ((scaleOf (resDivOf3 F2 J).2.2 : ℚ) /
    (((resDivOf3 F2 J).1 : ℚ) * N)) R.toRed
  change (ratTail3 inp J (suppQ3 F2 J.C (resDivOf3 F2 J).2.1 (precNK3 J.C.n J.C.infExp (Mults.smul N m₁))) pc
      ((scaleOf (resDivOf3 F2 J).2.2 : ℚ) / (((resDivOf3 F2 J).1 : ℚ) * N))).Holds R
  rcases h : ratTail3 inp J (suppQ3 F2 J.C (resDivOf3 F2 J).2.1 (precNK3 J.C.n J.C.infExp (Mults.smul N m₁))) pc
      ((scaleOf (resDivOf3 F2 J).2.2 : ℚ) / (((resDivOf3 F2 J).1 : ℚ) * N)) with a' | _ | w
  · unfold ratTail3 at h
    refine remTail_holds3 hk hd _ (fun b hb0 => ?_) R hb a' h
    rw [List.mem_singleton] at hb0
    subst hb0
    exact ⟨by rw [Risch.NumField.toPoly_pX]; exact Polynomial.monic_X,
      by rw [Risch.NumField.toPoly_pX]; exact Polynomial.irreducible_X⟩
  · unfold ratTail3 at h
    exact remTail_notElem3 hk hd _ R hb (resFree_tail3 hS hlen _ hs' N hN1 pc hpcP (hwq _)) h
  · trivial

/-- **The rational path of `integrateK1` is sound.** -/
theorem integrateK1_rat_holds (J : AlgInput) (hk : kumSqf J.C = true) (hd : J.den ≠ 0)
    (hz : resZero3 (red J) = false) (hrat : resRational3 (red J) = true) (R : AlgReal J Ck L) :
    (integrateK1 J).Holds R := by
  rw [integrateK1_eq_V2]
  unfold integrateK1V2
  rw [dif_pos hk, if_neg hd, if_neg (by simp [hz]), if_pos hrat]
  exact ratBranch3_holds hk hd hrat R

/-- **The rational path of `integrateK1` is total.** -/
theorem integrateK1_rat_total (J : AlgInput) (hk : kumSqf J.C = true) (hd : J.den ≠ 0)
    (hz : resZero3 (red J) = false) (hrat : resRational3 (red J) = true) (why : AlgRefuse) :
    integrateK1 J ≠ .refused why := by
  rw [integrateK1_eq_V2]
  unfold integrateK1V2
  rw [dif_pos hk, if_neg hd, if_neg (by simp [hz]), if_pos hrat]
  exact ratBranch3_ne_refused (J := red J) ⟨⟨hk, hd⟩, (resRational3_iff (red J) hk hd).1 hrat⟩ (length_red J) hk why

end Risch.AlgC.M3
