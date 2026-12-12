import Risch.AlgC.M4.P8.RemValP
import Risch.AlgC.M2.RB.RemBlocks

/-!
# ADR 0062 P8-S4 (part): `gVal_remBlocksP`, the remainder's value

M2's `block_terms_B`/`gVal_remBlocks_B` on class P: each block's terms (`ldTermsP` over the factors of `μ`, `ldTrP_val`)
sum to `blockVal`, so the remainder's integrand is `g − Σ_b blockVal b` (the start is P4's `gP`, whose value is `g`).
The numerators are read on `n` coordinates (`pCoordsZ`), so each log argument has at most `n` numerator rows.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2 Risch.AlgC.M4
  Risch.AlgC.M4.P6 Risch.AlgC.M4.P7
open scoped Differential

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma kx_nil (R : AlgReal inp Ck L) (ρ : Ck) : R.kx ρ [] = 0 := by simp [AlgReal.kx]

/-- An `AElt`'s numerator on `n` coordinates. -/
lemma yVal_pCoordsZ (R : AlgReal inp Ck L) (ρ : Ck) (rows : List (List PQ)) (hlen : rows.length ≤ inp.C.n) :
    yVal R ρ (pCoordsZ inp.C.n rows) = ∑ i ∈ Finset.range rows.length, R.kx ρ (rows.getD i []) * R.y ^ i := by
  rw [yVal]
  simp only [pCoordsZ]
  rw [Fin.sum_univ_eq_sum_range (fun i => evZ R ρ (zqOf (rows.getD i []))  * R.y ^ i)]
  · symm
    refine Finset.sum_subset (Finset.range_subset_range.2 hlen) (fun i hi hni => ?_) |>.trans ?_
    · rw [List.getD_eq_default _ _ (by simpa using hni), kx_nil, zero_mul]
    · exact Finset.sum_congr rfl fun i _ => by rw [evZ_zqOf]

lemma yVal_yConstP (R : AlgReal inp Ck L) (ρ : Ck) (hn : 0 < inp.C.n) (D : ZQ) :
    yVal R ρ (yConst inp.C.n D) = evZ R ρ D := by
  rw [yVal, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [yConst]
  · intro r _ hr
    rw [yConst, if_neg (fun h => hr (Fin.ext h)), map_zero, zero_mul]
  · simp

/-- **One block's terms** sum to its value (`hb` at its roots, at most `n` numerator rows). -/
lemma block_termsP (hC : ClassP inp.C) (R : AlgReal inp Ck L) (b : PQ × List (PQ × AElt))
    (hb : ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n) :
    (∀ t ∈ (factorQ b.1).flatMap (fun fe => b.2.flatMap fun cu => ldTermsP inp.C fe.1 cu), t.1.d ≠ 0) ∧
    (((factorQ b.1).flatMap (fun fe => b.2.flatMap fun cu => ldTermsP inp.C fe.1 cu)).map
      fun t => algebraMap ℚ L t.2 * (P4.toGP R hC).eVal (powB inp.C.n) t.1).sum = blockVal R b := by
  have hn : 0 < inp.C.n := by have := hC.1.1; omega
  by_cases hμ : b.1 = 0
  · have h0 : factorQ b.1 = [] := by rw [hμ]; unfold factorQ; simp
    refine ⟨by simp [h0], ?_⟩
    rw [h0, blockVal, hμ]
    simp [rootsZ, CPolynomial.toPoly_zero]
  obtain ⟨-, -, hfac⟩ := factorQ_spec b.1 hμ
  have hterm : ∀ fe ∈ factorQ b.1, ∀ cu ∈ b.2,
      (∀ t ∈ ldTermsP inp.C fe.1 cu, t.1.d ≠ 0) ∧
      ((ldTermsP inp.C fe.1 cu).map fun t => algebraMap ℚ L t.2 * (P4.toGP R hC).eVal (powB inp.C.n) t.1).sum =
        ∑ ρ ∈ rootsZ Ck fe.1, algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2 := by
    intro fe hfe cu hcu
    obtain ⟨hlc, hirr, -⟩ := hfac fe hfe
    have hmon : (tp fe.1).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
    have hroot : ∀ ρ ∈ rootsZ Ck fe.1, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0 := fun ρ hρ =>
      hb ρ ((mem_rootsZ_iff_factorQ hμ ρ).2 ⟨fe, hfe, hρ⟩) cu hcu
    have hA : ∀ ρ ∈ rootsZ Ck fe.1, yVal R ρ (pCoordsZ inp.C.n cu.2.num) ≠ 0 := fun ρ hρ => by
      obtain ⟨hD, hu⟩ := hroot ρ hρ
      rw [yVal_pCoordsZ R ρ _ (hlen cu hcu)]
      intro h0; apply hu; rw [AlgReal.eval, h0, zero_div]
    have hD : ∀ ρ ∈ rootsZ Ck fe.1, yVal R ρ (yConst inp.C.n (zqOf cu.2.den)) ≠ 0 := fun ρ hρ => by
      rw [yVal_yConstP R ρ hn, evZ_zqOf]; exact (hroot ρ hρ).1
    obtain ⟨hdA, hvA⟩ := ldTrP_val hC R hmon hirr cu.1 _ hA
    obtain ⟨hdD, hvD⟩ := ldTrP_val hC R hmon hirr cu.1 _ hD
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [ldTermsP, List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · exact hdA
      · exact hdD
    rw [ldTermsP, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
      List.sum_nil, add_zero, hvA, hvD, map_one, one_mul, map_neg, map_one, neg_one_mul,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hAρ := hA ρ hρ
    have hDρ := hD ρ hρ
    rw [yVal_yConstP R ρ hn, evZ_zqOf] at hDρ ⊢
    rw [AlgReal.eval, ← yVal_pCoordsZ R ρ _ (hlen cu hcu)]
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨fe, hfe, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨cu, hcu, ht⟩ := List.mem_flatMap.1 ht
    exact (hterm fe hfe cu hcu).1 t ht
  simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  rw [List.map_congr_left (fun fe hfe => show ((fun fe => (List.map (fun t => algebraMap ℚ L t.2 *
      (P4.toGP R hC).eVal (powB inp.C.n) t.1) (List.map (fun cu => ldTermsP inp.C fe.1 cu) b.2).flatten).sum) fe) =
      (fun fe => ∑ ρ ∈ rootsZ Ck fe.1, (b.2.map fun cu =>
        algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum) fe from by
    simp only [List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun cu hcu => (hterm fe hfe cu hcu).2), list_finset_sum_comm])]
  rw [blockVal, sum_rootsZ_factorQ hμ]

lemma eVal_foldl_bsubP (hC : ClassP inp.C) (R : AlgReal inp Ck L) (ts : List (BElt × ℚ))
    (hts : ∀ t ∈ ts, t.1.d ≠ 0) (g : BElt) (hg : g.d ≠ 0) :
    (ts.foldl (fun g ta => bsub inp.C.n g ta.1 ta.2) g).d ≠ 0 ∧
    (P4.toGP R hC).eVal (powB inp.C.n) (ts.foldl (fun g ta => bsub inp.C.n g ta.1 ta.2) g) =
      (P4.toGP R hC).eVal (powB inp.C.n) g -
        (ts.map fun t => algebraMap ℚ L t.2 * (P4.toGP R hC).eVal (powB inp.C.n) t.1).sum := by
  induction ts generalizing g with
  | nil => simp [hg]
  | cons t ts ih =>
    have ht := hts t List.mem_cons_self
    have hg' : (bsub inp.C.n g t.1 t.2).d ≠ 0 := P7.pq_mul_ne hg ht
    obtain ⟨h1, h2⟩ := ih (fun t' h => hts t' (List.mem_cons_of_mem _ h)) _ hg'
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, eVal_bsub_P R hC g t.1 t.2 hg ht, List.map_cons, List.sum_cons]
    ring

/-- **P8-S4's remainder value** (`gVal_remBlocksP`): the remainder's integrand is `g − Σ_b blockVal b`. -/
theorem gVal_remBlocksP (hC : ClassP inp.C) (hd : inp.den ≠ 0) (bs : List (PQ × List (PQ × AElt)))
    (R : AlgReal inp Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0)
    (hlen : ∀ b ∈ bs, ∀ cu ∈ b.2, cu.2.num.length ≤ inp.C.n) :
    (remBlocksP inp bs).d ≠ 0 ∧ (R.toRem (remBlocksP inp bs)).gVal = R.gVal - (bs.map (blockVal R)).sum := by
  rw [remBlocksP, ← List.foldl_flatMap]
  set terms : PQ × List (PQ × AElt) → List (BElt × ℚ) := fun b =>
    (factorQ b.1).flatMap fun fe => b.2.flatMap fun cu => ldTermsP inp.C fe.1 cu with hterms
  have hts : ∀ t ∈ bs.flatMap terms, t.1.d ≠ 0 := fun t ht => by
    obtain ⟨b, hb', ht⟩ := List.mem_flatMap.1 ht
    exact (block_termsP hC R b (hb b hb') (hlen b hb')).1 t ht
  obtain ⟨hd', hv⟩ := eVal_foldl_bsubP hC R (bs.flatMap terms) hts (P4.gP inp) hd
  refine ⟨hd', ?_⟩
  rw [gVal_remIn_P R hC, hv, P4.eVal_gP R hC]
  have hsum : ((bs.flatMap terms).map fun t => algebraMap ℚ L t.2 *
      (P4.toGP R hC).eVal (powB inp.C.n) t.1).sum = (bs.map (blockVal R)).sum := by
    simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun b hb' => ?_)
    exact (block_termsP hC R b (hb b hb') (hlen b hb')).2
  rw [hsum]

end Risch.AlgC.M4.P8
