import Risch.AlgC.M2.RB.RemTerm

/-!
# ADR 0058 part B, B4: M2-S18 `gVal_remBlocks` (the remainder's value)

`remBlocks J bs` starts from `g − (g₀ − v₀′)` (`gFull`, `ratLd2`) and subtracts, for each block
`(μ, [(c, u)])`, each factor `μ_f` of `μ` (`factorQ`: monic irreducible, pairwise distinct, so the
distinct roots of `μ` are the disjoint union of theirs) and each `(c, u)`, the traces of `c·A′/A` and
`−c·D′/D` (`u = A/D`, `ldTr_val`): together `Σ_{μ(ρ)=0} c(ρ)·u(ρ)′/u(ρ)`, i.e. `blockVal`.
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

/-- A list sum of finset sums. -/
lemma list_finset_sum_comm {α ι M : Type*} [AddCommMonoid M] (l : List α) (s : Finset ι) (f : α → ι → M) :
    (l.map fun a => ∑ i ∈ s, f a i).sum = ∑ i ∈ s, (l.map fun a => f a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.sum_add_distrib]

variable {J : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- The fold of `bsub`s: denominators stay nonzero, values subtract. -/
lemma eVal_foldl_bsub_B (hS : SupBase J.C) (R : AlgReal J Ck L) (ts : List (BElt × ℚ))
    (hts : ∀ t ∈ ts, t.1.d ≠ 0) (g : BElt) (hg : g.d ≠ 0) :
    (ts.foldl (fun g ta => bsub J.C.n g ta.1 ta.2) g).d ≠ 0 ∧
    (R.toGE hS.eis).eVal (powB J.C.n) (ts.foldl (fun g ta => bsub J.C.n g ta.1 ta.2) g) =
      (R.toGE hS.eis).eVal (powB J.C.n) g -
        (ts.map fun t => algebraMap ℚ L t.2 * (R.toGE hS.eis).eVal (powB J.C.n) t.1).sum := by
  induction ts generalizing g with
  | nil => simp [hg]
  | cons t ts ih =>
    have ht := hts t List.mem_cons_self
    have hg' : (bsub J.C.n g t.1 t.2).d ≠ 0 := pq_mul_ne hg ht
    obtain ⟨h1, h2⟩ := ih (fun t' h => hts t' (List.mem_cons_of_mem _ h)) _ hg'
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2]
    have hb := GReal.eVal_bsub (R.toGE hS.eis) (powB J.C.n) g t.1 t.2 hg ht
    rw [show (gin J).C.n = J.C.n from rfl] at hb
    rw [hb, List.map_cons, List.sum_cons]
    ring

lemma eVal_foldl_bsub (hS : superM1 J.C = true) (R : AlgReal J Ck L) (ts : List (BElt × ℚ))
    (hts : ∀ t ∈ ts, t.1.d ≠ 0) (g : BElt) (hg : g.d ≠ 0) :
    (ts.foldl (fun g ta => bsub J.C.n g ta.1 ta.2) g).d ≠ 0 ∧
    (R.toG hS).eVal (powB J.C.n) (ts.foldl (fun g ta => bsub J.C.n g ta.1 ta.2) g) =
      (R.toG hS).eVal (powB J.C.n) g -
        (ts.map fun t => algebraMap ℚ L t.2 * (R.toG hS).eVal (powB J.C.n) t.1).sum :=
  eVal_foldl_bsub_B (supBase_of_superM1 hS) R ts hts g hg

section CurveB

variable {T : PQ} (hS : SupBase J.C) (hT : superF J.C = some T)
include hS hT

/-- An `AElt`'s numerator in coordinates: `Σᵢ numᵢ(ρ)·yⁱ`. -/
lemma yVal_yCoords_B (R : AlgReal J Ck L) (ρ : Ck) (rows : List (List PQ)) :
    yVal R ρ (yCoords J.C.n T rows) =
      ∑ i ∈ Finset.range rows.length, R.kx ρ (rows.getD i []) * R.y ^ i := by
  have hn := n_pos_B hS hT
  have hyn := y_pow_vx_B hS hT R
  rw [yVal]
  have h1 : ∀ r : Fin J.C.n, evZ R ρ (yCoords J.C.n T rows r) * R.y ^ (r : ℕ) =
      ∑ k ∈ Finset.range rows.length, if k % J.C.n = r then
        R.kx ρ (rows.getD k []) * R.y ^ k else 0 := fun r => by
    rw [yCoords, map_list_sum, List.map_map, Risch.GC.list_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply]
    split_ifs with hk
    · rw [map_mul, evZ_C, evZ_zqOf, ← vxHom_apply, map_pow, vxHom_apply, ← hyn, ← hk]
      have : R.y ^ k = (R.y ^ J.C.n) ^ (k / J.C.n) * R.y ^ (k % J.C.n) := by
        rw [← pow_mul, ← pow_add, Nat.div_add_mod]
      rw [this]; ring
    · rw [map_zero, zero_mul]
  rw [Fintype.sum_congr _ _ h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single ⟨k % J.C.n, Nat.mod_lt _ hn⟩]
  · simp
  · intro r _ hr
    rw [if_neg]; exact fun h => hr (Fin.ext h.symm)
  · simp

/-- A denominator in coordinates. -/
lemma yVal_yConst_B (R : AlgReal J Ck L) (ρ : Ck) (D : ZQ) :
    yVal R ρ (yConst J.C.n D) = evZ R ρ D := by
  have hn := n_pos_B hS hT
  rw [yVal, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [yConst]
  · intro r _ hr
    rw [yConst, if_neg (fun h => hr (Fin.ext h)), map_zero, zero_mul]
  · simp

/-- **One block's terms** sum to its value (`hb` at its roots). -/
lemma block_terms_B (R : AlgReal J Ck L) (b : PQ × List (PQ × AElt))
    (hb : ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) :
    (∀ t ∈ (factorQ b.1).flatMap (fun fe => b.2.flatMap fun cu => ldTerms J.C.n T fe.1 cu), t.1.d ≠ 0) ∧
    (((factorQ b.1).flatMap (fun fe => b.2.flatMap fun cu => ldTerms J.C.n T fe.1 cu)).map
      fun t => algebraMap ℚ L t.2 * (R.toGE hS.eis).eVal (powB J.C.n) t.1).sum = blockVal R b := by
  by_cases hμ : b.1 = 0
  · have h0 : factorQ b.1 = [] := by rw [hμ]; unfold factorQ; simp
    refine ⟨by simp [h0], ?_⟩
    rw [h0, blockVal, hμ]
    simp [rootsZ, CPolynomial.toPoly_zero]
  obtain ⟨-, -, hfac⟩ := factorQ_spec b.1 hμ
  -- per factor and entry
  have hterm : ∀ fe ∈ factorQ b.1, ∀ cu ∈ b.2,
      (∀ t ∈ ldTerms J.C.n T fe.1 cu, t.1.d ≠ 0) ∧
      ((ldTerms J.C.n T fe.1 cu).map fun t => algebraMap ℚ L t.2 * (R.toGE hS.eis).eVal (powB J.C.n) t.1).sum =
        ∑ ρ ∈ rootsZ Ck fe.1, algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2 := by
    intro fe hfe cu hcu
    obtain ⟨hlc, hirr, -⟩ := hfac fe hfe
    have hmon : (tp fe.1).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
    have hfe0 : fe.1 ≠ 0 := fun h0 => hirr.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
    have hroot : ∀ ρ ∈ rootsZ Ck fe.1, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0 := fun ρ hρ =>
      hb ρ ((mem_rootsZ_iff_factorQ hμ ρ).2 ⟨fe, hfe, hρ⟩) cu hcu
    have hA : ∀ ρ ∈ rootsZ Ck fe.1, yVal R ρ (yCoords J.C.n T cu.2.num) ≠ 0 := fun ρ hρ => by
      obtain ⟨hD, hu⟩ := hroot ρ hρ
      rw [yVal_yCoords_B hS hT]
      intro h0; apply hu; rw [AlgReal.eval, h0, zero_div]
    have hD : ∀ ρ ∈ rootsZ Ck fe.1, yVal R ρ (yConst J.C.n (zqOf cu.2.den)) ≠ 0 := fun ρ hρ => by
      rw [yVal_yConst_B hS hT, evZ_zqOf]; exact (hroot ρ hρ).1
    obtain ⟨hdA, hvA⟩ := ldTr_val_B hS hT R hmon hirr cu.1 _ hA
    obtain ⟨hdD, hvD⟩ := ldTr_val_B hS hT R hmon hirr cu.1 _ hD
    refine ⟨fun t ht => ?_, ?_⟩
    · simp only [ldTerms, List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · exact hdA
      · exact hdD
    rw [ldTerms, List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons,
      List.sum_nil, add_zero, hvA, hvD, map_one, one_mul, map_neg, map_one, neg_one_mul,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have hAρ := hA ρ hρ
    have hDρ := hD ρ hρ
    rw [yVal_yConst_B hS hT, evZ_zqOf] at hDρ ⊢
    rw [AlgReal.eval, ← yVal_yCoords_B hS hT]
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  refine ⟨fun t ht => ?_, ?_⟩
  · obtain ⟨fe, hfe, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨cu, hcu, ht⟩ := List.mem_flatMap.1 ht
    exact (hterm fe hfe cu hcu).1 t ht
  simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
  rw [List.map_congr_left (fun fe hfe => show ((fun fe => (List.map (fun t => algebraMap ℚ L t.2 *
      (R.toGE hS.eis).eVal (powB J.C.n) t.1) (List.map (fun cu => ldTerms J.C.n T fe.1 cu) b.2).flatten).sum) fe) =
      (fun fe => ∑ ρ ∈ rootsZ Ck fe.1, (b.2.map fun cu =>
        algebraMap Ck L (cval ρ cu.1) * (R.eval ρ cu.2)′ / R.eval ρ cu.2).sum) fe from by
    simp only [List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun cu hcu => (hterm fe hfe cu hcu).2), list_finset_sum_comm])]
  rw [blockVal, sum_rootsZ_factorQ hμ]

end CurveB

section Curve

variable {T : PQ} (hS : superM1 J.C = true) (hT : superF J.C = some T)
include hS hT

/-- An `AElt`'s numerator in coordinates: `Σᵢ numᵢ(ρ)·yⁱ`. -/
lemma yVal_yCoords (R : AlgReal J Ck L) (ρ : Ck) (rows : List (List PQ)) :
    yVal R ρ (yCoords J.C.n T rows) =
      ∑ i ∈ Finset.range rows.length, R.kx ρ (rows.getD i []) * R.y ^ i :=
  yVal_yCoords_B (supBase_of_superM1 hS) hT R ρ rows

/-- A denominator in coordinates. -/
lemma yVal_yConst (R : AlgReal J Ck L) (ρ : Ck) (D : ZQ) :
    yVal R ρ (yConst J.C.n D) = evZ R ρ D :=
  yVal_yConst_B (supBase_of_superM1 hS) hT R ρ D

/-- **One block's terms** sum to its value (`hb` at its roots). -/
lemma block_terms (R : AlgReal J Ck L) (b : PQ × List (PQ × AElt))
    (hb : ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) :
    (∀ t ∈ (factorQ b.1).flatMap (fun fe => b.2.flatMap fun cu => ldTerms J.C.n T fe.1 cu), t.1.d ≠ 0) ∧
    (((factorQ b.1).flatMap (fun fe => b.2.flatMap fun cu => ldTerms J.C.n T fe.1 cu)).map
      fun t => algebraMap ℚ L t.2 * (R.toG hS).eVal (powB J.C.n) t.1).sum = blockVal R b :=
  block_terms_B (supBase_of_superM1 hS) hT R b hb

end Curve

/-- `ratB`'s value. -/
lemma eVal_ratB_B (hS : SupBase J.C) (R : AlgReal J Ck L) (q : PQ × PQ) :
    (R.toGE hS.eis).eVal (powB J.C.n) (ratB J.C.n q) = R.vx q.1 / R.vx q.2 := by
  obtain ⟨T, hT, -⟩ := hS.sup
  have hn := n_pos_B hS hT
  rw [GReal.eVal]
  congr 1
  change ∑ k ∈ Finset.range J.C.n, _ = _
  rw [Finset.sum_eq_single 0]
  · rw [ratB, lget_map_range _ hn, if_pos rfl,
      show (R.toGE hS.eis).bL (powB J.C.n) 0 = R.y ^ 0 from (R.toGE hS.eis).bL_powB 0 hn, pow_zero, mul_one]
    rfl
  · intro k hk hk0
    rw [ratB, lget_map_range (fun k => if k = 0 then q.1 else 0) (Finset.mem_range.1 hk), if_neg hk0]
    simp [GReal.vx, CPolynomial.toPoly_zero]
  · intro h; exact absurd (Finset.mem_range.2 hn) h

lemma eVal_ratB (hS : superM1 J.C = true) (R : AlgReal J Ck L) (q : PQ × PQ) :
    (R.toG hS).eVal (powB J.C.n) (ratB J.C.n q) = R.vx q.1 / R.vx q.2 :=
  eVal_ratB_B (supBase_of_superM1 hS) R q

/-- **M2-S18 (new).** The remainder's value: in every realization, `remIn J (remBlocks J bs)`'s
integrand is `g − Σ blockVal − (g₀ − v₀′)` (blocks whose `u(ρ) ≠ 0` and denominators nonzero at
every root). Both residue paths use it (review 2's L-3): R-B with `bs = logBlocks …`, and the
rational-residue path (part A's `resBranchA` up to its `ratCert` tail, e.g. `iB`) with the one block
`bs = [(z, [(a, u)])]` that `toR2` makes of its log (`a = 1/(m·N)`, `u` from `prinOf`). -/
theorem gVal_remBlocks_B {J : AlgInput} (hS : SupBase J.C) (hd : J.den ≠ 0)
    (hlen : J.num.length ≤ J.C.n) (bs : List (PQ × List (PQ × AElt)))
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) :
    (R.toRem (remBlocks J bs)).gVal =
      R.gVal - (bs.map (blockVal R)).sum - (g0Val R - (R.eval 0 (ratV2 J))′) := by
  obtain ⟨T, hT, -⟩ := hS.sup
  rw [gVal_remIn_E hS.eis R, remBlocks]
  simp only [hT, Option.getD_some]
  rw [← List.foldl_flatMap]
  set terms : PQ × List (PQ × AElt) → List (BElt × ℚ) := fun b =>
    (factorQ b.1).flatMap fun fe => b.2.flatMap fun cu => ldTerms J.C.n T fe.1 cu with hterms
  have hts : ∀ t ∈ bs.flatMap terms, t.1.d ≠ 0 := fun t ht => by
    obtain ⟨b, hb', ht⟩ := List.mem_flatMap.1 ht
    exact (block_terms_B hS hT R b (hb b hb')).1 t ht
  -- the start `g − (g₀ − v₀′)`
  obtain ⟨hq0, hqv⟩ := ratLd2_val_E hS.eis hd R
  have hq0' : (ratLd2 J).2 ≠ 0 := fun h0 => hq0 (by rw [h0]; simp [AlgReal.vx, CPolynomial.toPoly_zero])
  have hgd : (gFull J).d ≠ 0 := hd
  have hstart : (bsub J.C.n (gFull J) (ratB J.C.n (ratLd2 J)) 1).d ≠ 0 := pq_mul_ne hgd hq0'
  have hsv : (R.toGE hS.eis).eVal (powB J.C.n) (bsub J.C.n (gFull J) (ratB J.C.n (ratLd2 J)) 1) =
      R.gVal - (g0Val R - (R.eval 0 (ratV2 J))′) := by
    have hb := GReal.eVal_bsub (R.toGE hS.eis) (powB J.C.n) (gFull J) (ratB J.C.n (ratLd2 J)) 1 hgd hq0'
    rw [show (gin J).C.n = J.C.n from rfl] at hb
    rw [hb, eVal_gFull_E hS.eis hlen R, eVal_ratB_B hS R, hqv, map_one, one_mul]
  obtain ⟨-, hv⟩ := eVal_foldl_bsub_B hS R (bs.flatMap terms) hts _ hstart
  rw [hv, hsv]
  have hsum : ((bs.flatMap terms).map fun t => algebraMap ℚ L t.2 *
      (R.toGE hS.eis).eVal (powB J.C.n) t.1).sum = (bs.map (blockVal R)).sum := by
    simp only [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun b hb' => ?_)
    exact (block_terms_B hS hT R b (hb b hb')).2
  rw [hsum]
  ring

theorem gVal_remBlocks {J : AlgInput} (hS : superM1 J.C = true) (hd : J.den ≠ 0)
    (hlen : J.num.length ≤ J.C.n) (bs : List (PQ × List (PQ × AElt)))
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal J Ck L)
    (hb : ∀ b ∈ bs, ∀ ρ ∈ rootsZ Ck b.1, ∀ cu ∈ b.2, R.kx ρ cu.2.den ≠ 0 ∧ R.eval ρ cu.2 ≠ 0) :
    (R.toRem (remBlocks J bs)).gVal =
      R.gVal - (bs.map (blockVal R)).sum - (g0Val R - (R.eval 0 (ratV2 J))′) :=
  gVal_remBlocks_B (supBase_of_superM1 hS) hd hlen bs R hb

end Risch.AlgC.M2
