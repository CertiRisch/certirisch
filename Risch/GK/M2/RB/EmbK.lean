import Risch.GK.M2.RB.PsiLinK
import Risch.GK.M4.P6.ResNFP

/-!
# ADR 0065 GK group 4 (over a constant field `K`): the embeddings `τ_ρ : Kᵢ → Ck` and `psiBlockNF`'s trace

Port of `Risch/AlgC/M2/RB/NFEmb.lean`, `PsiTrace.lean` and the first part of `PsiFactor.lean` over `K`, for a residue
field presented by a passing witness (decision 7: `Kᵢ = NF (presField w)`, `ι = presHom` in proofs, S-K6):

* **`embP R w h ρ hρ`**: `τ_ρ : NF (presField w) →+* Ck` over `K` (`τ_ρ ∘ ι = algebraMap K Ck`) with `τ_ρ(θ) = ρ`, for
  a root `ρ` of `R` (through `K[z]/(R) ≃ NF M`, group 3's `Ψμ`); `embP_ι`, `embP_θ`, `embP_apply`
  (`τ_ρ y = Σₖ coordₖ(y)·ρᵏ`, coordinates over `K` by `backOf`), `embP_mem`, `embP_surj` (onto `K(ρ)`), `embPE`;
* **`trKi_eq`**: `Tr_{Kᵢ/K}` as `psiBlockNF` computes it (`trKi`, with `psK`'s power sums of `Rᵢ`) is, in `Ck`,
  `Σ_{Rᵢ(ρ)=0} τ_ρ(x)`;
* **`minpoly_factorK`**, **`avgOverK_factor`**: at a root `β` of `τ_ρ(S)`, `S` monic irreducible over `Kᵢ`, the
  minimal polynomial over `K(ρ)` is `τ_ρ(S)` and `π_ρ(β) = τ_ρ(π_S)` (`π_ρ` relative to `K`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Risch.GK.M2

open Polynomial CompPoly Risch Risch.GC Risch.NumField Risch.AlgCK IntermediateField

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K]
variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Algebra K Ck]

section Emb

variable (R : Poly K) (w : PresW) (h : checkPres R w = true) [Fact (Irreducible (tp R))]

/-- `θ` is a root of `R^ι`. -/
lemma presRoot : (tp R).eval₂ (presHom R w h) (NF.ofCPoly w.θ : NF (presField w)) = 0 := by
  obtain ⟨-, ι, hι, hroot, -⟩ := checkPres_sound R w h
  rw [← presHom_eq R w h ι hι, ← eval_map]; exact hroot

/-- `θ` generates `NF M` over `K`. -/
lemma presGen (y : NF (presField w)) : ∃ p : K[X], p.eval₂ (presHom R w h) (NF.ofCPoly w.θ) = y := by
  have := fact_presField R w h
  exact ⟨_, Risch.GK.M4.P6.eval₂_backPoly R w h (RingHom.id _) (presHom R w h) (fun k => rfl) y⟩

variable (ρ : Ck) (hρ : (tp R).eval₂ (algebraMap K Ck) ρ = 0)

/-- **`τ_ρ : Kᵢ → Ck` over `K`**, `θ ↦ ρ`. -/
noncomputable def embP : NF (presField w) →+* Ck :=
  haveI := fact_presField R w h
  (AdjoinRoot.lift (algebraMap K Ck) ρ hρ).comp
    (Risch.GK.M4.P6.Ψμ (presHom R w h) R (NF.ofCPoly w.θ) (presRoot R w h) (presGen R w h) :
      NF (presField w) →+* AdjoinRoot (tp R))

lemma embP_ι (k : K) : embP R w h ρ hρ (ιOf w k) = algebraMap K Ck k := by
  have := fact_presField R w h
  unfold embP
  rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, ← presHom_apply R w h,
    Risch.GK.M4.P6.Ψμ_e, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

lemma embP_θ : embP R w h ρ hρ (NF.ofCPoly w.θ) = ρ := by
  have := fact_presField R w h
  unfold embP
  rw [RingHom.comp_apply, RingEquiv.coe_toRingHom, Risch.GK.M4.P6.Ψμ_γ, AdjoinRoot.lift_root]

/-- `τ_ρ y = Σₖ coordₖ(y)·ρᵏ` (coordinates over `K`, `backOf`). -/
lemma embP_apply (y : NF (presField w)) :
    embP R w h ρ hρ y = ∑ k ∈ Finset.range R.natDegree, algebraMap K Ck (crdK R.natDegree w y k) * ρ ^ k := by
  have := fact_presField R w h
  have := Risch.GK.M4.P6.eval₂_backPoly R w h (embP R w h ρ hρ) (algebraMap K Ck) (embP_ι R w h ρ hρ) y
  rw [← this, embP_θ, Risch.GK.M4.P6.tp_backPoly, eval₂_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval₂_mul, eval₂_C, eval₂_X_pow]
  rfl

lemma embP_mem (y : NF (presField w)) : embP R w h ρ hρ y ∈ IntermediateField.adjoin K {ρ} := by
  rw [embP_apply]
  exact sum_mem fun k _ => mul_mem (IntermediateField.algebraMap_mem _ _)
    (pow_mem (subset_adjoin K {ρ} rfl) _)

/-- `τ_ρ` into `K(ρ)`. -/
noncomputable def embPK : NF (presField w) →+* IntermediateField.adjoin K {ρ} :=
  (embP R w h ρ hρ).codRestrict (IntermediateField.adjoin K {ρ}) (embP_mem R w h ρ hρ)

lemma embPK_coe (y : NF (presField w)) :
    ((embPK R w h ρ hρ y : IntermediateField.adjoin K {ρ}) : Ck) = embP R w h ρ hρ y := rfl

lemma embPK_surj (hm : (tp R).Monic) (hR : ρ ∈ rootsZK Ck R) : Function.Surjective (embPK R w h ρ hρ) := by
  rintro ⟨z, hz⟩
  obtain ⟨a, rfl⟩ := adjoin_repK R hm Fact.out ρ hR z hz
  refine ⟨∑ j, ιOf w (a j) * (NF.ofCPoly w.θ) ^ (j : ℕ), Subtype.ext ?_⟩
  rw [embPK_coe, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, embP_ι, embP_θ]

/-- **`τ_ρ : Kᵢ ≃ K(ρ)`.** -/
noncomputable def embPE (hm : (tp R).Monic) (hR : ρ ∈ rootsZK Ck R) :
    NF (presField w) ≃+* IntermediateField.adjoin K {ρ} :=
  haveI := fact_presField R w h
  RingEquiv.ofBijective (embPK R w h ρ hρ) ⟨(embPK R w h ρ hρ).injective, embPK_surj R w h ρ hρ hm hR⟩

lemma embPE_coe (hm : (tp R).Monic) (hR : ρ ∈ rootsZK Ck R) (y : NF (presField w)) :
    ((embPE R w h ρ hρ hm hR y : IntermediateField.adjoin K {ρ}) : Ck) = embP R w h ρ hρ y := rfl

lemma embP_ofRat (q : ℚ) : embP R w h ρ hρ (NF.ofRat q) = (q : Ck) := by
  have := fact_presField R w h
  rw [← ratCast_eq_ofRat, map_ratCast]

end Emb

/-! ## The trace -/

omit [ClassCBase K] in
/-- A monic irreducible `R` over `K` has distinct roots in `Ck`. -/
lemma roots_nodup_of_irredK (R : Poly K) (hR : Irreducible (tp R)) :
    ((tp R).map (algebraMap K Ck)).roots.Nodup :=
  nodup_roots ((hR.separable).map)

omit [ClassCBase K] in
/-- Power sums over `rootsZK`. -/
lemma sum_rootsZK_pow (R : Poly K) (hR : Irreducible (tp R)) (j : ℕ) :
    ∑ ρ ∈ rootsZK Ck R, ρ ^ j = Risch.AlgC.M2.psumR ((tp R).map (algebraMap K Ck)) j := by
  classical
  rw [rootsZK, Risch.AlgC.M2.sum_toFinset_of_nodup _ (roots_nodup_of_irredK R hR)]
  rfl

omit [ClassCBase K] in
/-- `psK`'s power sums of a monic `R` over `K`, in `Ck`. -/
lemma psK_cast (R : Poly K) (hm : R.leadingCoeff = 1) (N k : ℕ) (hk : k < N) :
    algebraMap K Ck ((psK R N).getD k 0) = Risch.AlgC.M2.psumR ((tp R).map (algebraMap K Ck)) k := by
  let _ : Inhabited Ck := ⟨0⟩
  let _ : Inhabited K := ⟨0⟩
  set a : Array K := ((List.range (R.natDegree + 1)).map fun i => R.coeff i / R.leadingCoeff).toArray
  have hsize : R.natDegree < a.size := by simp [a]
  have h1 := Risch.AlgC.M2.psGen_map (algebraMap K Ck) castK a R.natDegree hsize N k hk
  have hgetD : (psK R N).getD k 0 = (psK R N)[k]! := by rw [Array.getElem!_eq_getD]; rfl
  rw [hgetD, show psK R N = Risch.AlgC.M2.psGen castK a R.natDegree N from rfl, ← h1]
  have hfun : (fun q : ℚ => algebraMap K Ck (castK q)) = fun q : ℚ => (q : Ck) := funext fun q => by
    simp [castK]
  rw [hfun]
  have hmon : (tp R).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hm]
  refine Risch.AlgC.M2.psGen_get _ (hmon.map _) (IsAlgClosed.splits _) _ R.natDegree
    (by rw [natDegree_map, CPolynomial.natDegree_toPoly]) (fun i hi => ?_) N k hk
  rw [getElem!_pos (a.map _) i (by simp [a]; omega), Array.getElem_map]
  simp only [a, coeff_map, List.getElem_toArray, List.getElem_map, List.getElem_range, hm, div_one]
  exact congrArg _ (CPolynomial.coeff_toPoly R i)

/-- **`trKi` is the sum over the embeddings** (`Tr_{Kᵢ/K}`). -/
theorem trKi_eq (R : Poly K) (w : PresW) (h : checkPres R w = true) [Fact (Irreducible (tp R))]
    (hm : R.leadingCoeff = 1) (x : NF (presField w)) :
    algebraMap K Ck (trKi R.natDegree w (psK R R.natDegree) x) =
      ∑ ρ ∈ (rootsZK Ck R).attach, embP R w h ρ.1
        ((mem_rootsZK (ne_zero_of_lcK hm) ρ.1).1 ρ.2) x := by
  set f := (tp R).map (algebraMap K Ck)
  have hL : algebraMap K Ck (trKi R.natDegree w (psK R R.natDegree) x) = ∑ k ∈ Finset.range R.natDegree,
      algebraMap K Ck (crdK R.natDegree w x k) * Risch.AlgC.M2.psumR f k := by
    unfold trKi
    rw [map_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Function.comp_apply, map_mul]
    rw [psK_cast R hm R.natDegree k (Finset.mem_range.1 hk)]
  rw [hL]
  simp only [embP_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_attach (rootsZK Ck R) (fun ρ => ρ ^ k), sum_rootsZK_pow R Fact.out k]

/-! ## The factors of `R_j` over `Kᵢ`, seen at `ρ` -/

section Factor

variable (R : Poly K) (w : PresW) (h : checkPres R w = true) [Fact (Irreducible (tp R))]
variable (ρ : Ck) (hρ : (tp R).eval₂ (algebraMap K Ck) ρ = 0) (hm : (tp R).Monic) (hR : ρ ∈ rootsZK Ck R)

/-- **The minimal polynomial over `K(ρ)` of a root of `τ_ρ(S)`**, `S` monic irreducible over `Kᵢ`. -/
theorem minpoly_factorK [Fact (Irreducible (presField w).poly)] (S : Poly (NF (presField w)))
    (hlc : S.leadingCoeff = 1) (hirr : Irreducible (tp S))
    (β : Ck) (hβ : ((tp S).map (embP R w h ρ hρ)).eval β = 0) :
    minpoly (IntermediateField.adjoin K {ρ}) β = (tp S).map (embPE R w h ρ hρ hm hR).toRingHom := by
  have hmon : (tp S).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  have hcomp : (algebraMap (IntermediateField.adjoin K {ρ}) Ck).comp (embPE R w h ρ hρ hm hR).toRingHom =
      embP R w h ρ hρ := RingHom.ext fun y => rfl
  refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ (hmon.map _)).symm
  · have := (MulEquiv.irreducible_iff (Polynomial.mapEquiv (embPE R w h ρ hρ hm hR)).toMulEquiv).2 hirr
    simpa using this
  · rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map, hcomp, hβ]

include hm hR in
/-- **`π_ρ` (relative to `K`) at a root of `τ_ρ(S)`** is `τ_ρ(π_S)`. -/
theorem avgOverK_factor [Fact (Irreducible (presField w).poly)] (S : Poly (NF (presField w)))
    (hlc : S.leadingCoeff = 1) (hirr : Irreducible (tp S))
    (β : Ck) (hβ : ((tp S).map (embP R w h ρ hρ)).eval β = 0) :
    avgOverF K ρ β = embP R w h ρ hρ (Risch.AlgC.M2.piOf (presField w) S) := by
  have hnat : (tp S).natDegree = S.natDegree := (CPolynomial.natDegree_toPoly S).symm
  have hd : 1 ≤ S.natDegree := by rw [← hnat]; exact hirr.natDegree_pos
  have hnc : (tp S).nextCoeff = S.coeff (S.natDegree - 1) := by
    rw [nextCoeff, hnat, ite_eq_right_iff.2 (fun h0 => absurd h0 (show ¬ CPolynomial.natDegree S = 0 by omega))]
    exact (CPolynomial.coeff_toPoly S _).symm
  have hget : ((List.range (S.natDegree + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray[S.natDegree - 1]! =
      S.coeff (S.natDegree - 1) := by
    rw [getElem!_pos _ _ (by simp)]
    simp [hlc]
  rw [avgOverF, minpoly_factorK R w h ρ hρ hm hR S hlc hirr β hβ, natDegree_map,
    nextCoeff_map (f := (embPE R w h ρ hρ hm hR).toRingHom) (embPE R w h ρ hρ hm hR).injective, hnc, hnat,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, embPE_coe, Risch.AlgC.M2.piOf, hget, map_mul, map_neg,
    embP_ofRat]
  push_cast
  ring

/-- The roots of `τ_ρ(S)`. -/
noncomputable def rootsSK [Fact (Irreducible (presField w).poly)] (S : Poly (NF (presField w))) : Finset Ck :=
  open Classical in ((tp S).map (embP R w h ρ hρ)).roots.toFinset

omit hm hR in
lemma mem_rootsSK [Fact (Irreducible (presField w).poly)] (S : Poly (NF (presField w))) (hS : S ≠ 0) (β : Ck) :
    β ∈ rootsSK R w h ρ hρ S ↔ ((tp S).map (embP R w h ρ hρ)).eval β = 0 := by
  classical
  have h0 : (tp S).map (embP R w h ρ hρ) ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff (embP R w h ρ hρ).injective]
    intro h; exact hS (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  rw [rootsSK, Multiset.mem_toFinset, mem_roots h0, IsRoot]

omit hm hR in
/-- `τ_ρ` of `R_j`'s image over `Kᵢ` is `R_j` in `Ck`. -/
lemma map_pmK [Fact (Irreducible (presField w).poly)] (Rj : Poly K) :
    (tp (CM.pm (presHom R w h) Rj)).map (embP R w h ρ hρ) = (tp Rj).map (algebraMap K Ck) := by
  rw [CM.toPoly_pm, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun k => embP_ι R w h ρ hρ k

include hm hR in
/-- **`R_j`'s roots split along the factors over `Kᵢ` (the run's `FDk`), seen at `ρ`.** -/
theorem sum_rootsZK_factorNF [Fact (Irreducible (presField w).poly)] {M : Type*} [AddCommMonoid M] (Rj : Poly K)
    (hRj : Rj ≠ 0) (g : Ck → M) :
    ∑ β ∈ rootsZK Ck Rj, g β =
      (((Risch.GK.C4.FDk (presField w)).factor (CM.pm (presHom R w h) Rj)).map
        fun fe => ∑ β ∈ rootsSK R w h ρ hρ fe.1, g β).sum := by
  classical
  set L := (Risch.GK.C4.FDk (presField w)).factor (CM.pm (presHom R w h) Rj)
  have hlift : CM.pm (presHom R w h) Rj ≠ 0 := by
    intro h0
    have := congrArg (fun q => (tp q).map (embP R w h ρ hρ)) h0
    simp only [map_pmK, CPolynomial.toPoly_zero, Polynomial.map_zero] at this
    rw [Polynomial.map_eq_zero_iff (algebraMap K Ck).injective] at this
    exact hRj (CPolynomial.toPoly_injective (by rw [this, CPolynomial.toPoly_zero]))
  obtain ⟨hexp, hnd, hfac⟩ := ((Risch.GK.C4.FDk (presField w)).spec _ hlift)
  have hne : ∀ fe ∈ L, fe.1 ≠ 0 := fun fe hfe => by
    have := (hfac fe hfe).1
    rintro h0; rw [h0] at this
    rw [CPolynomial.leadingCoeff_toPoly, CPolynomial.toPoly_zero, leadingCoeff_zero] at this
    exact zero_ne_one this
  have hmem : ∀ β, β ∈ rootsZK Ck Rj ↔ ∃ fe ∈ L, β ∈ rootsSK R w h ρ hρ fe.1 := by
    intro β
    rw [mem_rootsZK hRj β, ← eval_map, ← map_pmK R w h ρ hρ Rj]
    conv_lhs => rw [← hexp]
    rw [CPolynomial.toPoly_mul, CPolynomial.C_toPoly, Polynomial.map_mul, Polynomial.map_C, eval_mul,
      eval_C, mul_eq_zero, ← CPolynomial.ringEquiv_apply, map_list_prod, List.map_map,
      Polynomial.map_list_prod, eval_list_prod, List.map_map, List.map_map, List.prod_eq_zero_iff]
    have hlc : embP R w h ρ hρ (CM.pm (presHom R w h) Rj).leadingCoeff ≠ 0 := by
      rw [_root_.map_ne_zero]; intro h0
      exact hlift (CPolynomial.toPoly_injective (by
        rw [CPolynomial.toPoly_zero]
        exact leadingCoeff_eq_zero.1 (by rw [← CPolynomial.leadingCoeff_toPoly]; exact h0)))
    simp only [hlc, false_or, List.mem_map, Function.comp_apply, CPolynomial.ringEquiv_apply,
      CPolynomial.toPoly_pow, Polynomial.map_pow, eval_pow]
    constructor
    · rintro ⟨fe, hfe, h0⟩
      exact ⟨fe, hfe, (mem_rootsSK R w h ρ hρ fe.1 (hne fe hfe) β).2
        (pow_eq_zero_iff (by have := (hfac fe hfe).2.2; omega) |>.1 h0)⟩
    · rintro ⟨fe, hfe, h0⟩
      exact ⟨fe, hfe, by rw [(mem_rootsSK R w h ρ hρ fe.1 (hne fe hfe) β).1 h0,
        zero_pow (by have := (hfac fe hfe).2.2; omega)]⟩
  have hdisj : ∀ S ∈ L.map (·.1), ∀ S' ∈ L.map (·.1), S ≠ S' →
      Disjoint (rootsSK R w h ρ hρ S) (rootsSK R w h ρ hρ S') := by
    intro S hS S' hS' hSS'
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.1 hS
    obtain ⟨fe', hfe', rfl⟩ := List.mem_map.1 hS'
    refine Finset.disjoint_left.2 fun β h1 h2 => hSS' ?_
    have e1 := minpoly_factorK R w h ρ hρ hm hR fe.1 (hfac fe hfe).1 (hfac fe hfe).2.1 β
      ((mem_rootsSK R w h ρ hρ _ (hne fe hfe) β).1 h1)
    have e2 := minpoly_factorK R w h ρ hρ hm hR fe'.1 (hfac fe' hfe').1 (hfac fe' hfe').2.1 β
      ((mem_rootsSK R w h ρ hρ _ (hne fe' hfe') β).1 h2)
    exact CPolynomial.toPoly_injective
      (Polynomial.map_injective _ (embPE R w h ρ hρ hm hR).injective (e1.symm.trans e2))
  have hU : rootsZK Ck Rj = (L.map (·.1)).toFinset.biUnion (rootsSK R w h ρ hρ) := by
    ext β
    rw [hmem, Finset.mem_biUnion]
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨fe, hfe, h⟩; exact ⟨fe.1, ⟨fe, hfe, rfl⟩, h⟩
    · rintro ⟨S, ⟨fe, hfe, rfl⟩, h⟩; exact ⟨fe, hfe, h⟩
  rw [hU, Finset.sum_biUnion (fun S hS S' hS' h => hdisj S (by simpa using hS) S' (by simpa using hS') h),
    List.sum_toFinset _ hnd, List.map_map]
  rfl

end Factor

end Risch.GK.M2
