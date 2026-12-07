import Risch.AlgC.M3.PathZero3
import Risch.AlgC.M3.TorTexts3
import Risch.AlgC.M3.OrdComplete3
import Risch.AlgC.M3.OrdSound3
import Risch.AlgC.M3.CheckNF3
import Risch.AlgC.M2.RB.RBNotElemAux
import Risch.AlgC.M3.Fibre3
import Risch.AlgC.M3.SupportNK3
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

end Risch.AlgC.M3
