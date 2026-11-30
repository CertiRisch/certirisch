import Risch.AlgC.M2.RB.PsiBlock

/-!
# ADR 0058 part B, stage B2: `psiBlockNF`'s trace is the sum over the embeddings

`trQ x = Σₖ coordₖ(x)·pₖ(Rᵢ)` (`psiBlockNF`'s local trace, with `psGen`'s power sums of `Rᵢ`) is, in `Ck`,
`Σ_{Rᵢ(ρ)=0} τ_ρ(x)`, `τ_ρ(x) = Σₖ coordₖ(x)·ρᵏ` (`trQ_eq`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField Risch.GC Risch.GCInt

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- `τ_ρ` by coordinates (it is `embAt` at a root: `embAt_apply`). -/
noncomputable def tauV (P : CompPoly.Extension.ExtensionParams ℚ) (ρ : Ck) (x : NF P) : Ck :=
  ∑ i : Fin P.d, (x.coord i : Ck) * ρ ^ (i : ℕ)

/-- On a nodup multiset, the sum over its `toFinset` is the multiset sum. -/
lemma sum_toFinset_of_nodup {α M : Type*} [DecidableEq α] [AddCommMonoid M] (s : Multiset α)
    (hs : s.Nodup) (g : α → M) : ∑ a ∈ s.toFinset, g a = (s.map g).sum := by
  rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hs.dedup]

/-- A monic irreducible `R` over ℚ has distinct roots in `Ck`. -/
lemma roots_nodup_of_irred (R : PQ) (hR : Irreducible (tp R)) :
    ((tp R).map (algebraMap ℚ Ck)).roots.Nodup :=
  nodup_roots ((hR.separable).map)

/-- Power sums over `rootsZ`. -/
lemma sum_rootsZ_pow (R : PQ) (hR : Irreducible (tp R)) (j : ℕ) :
    ∑ ρ ∈ rootsZ Ck R, ρ ^ j = psumR ((tp R).map (algebraMap ℚ Ck)) j := by
  classical
  rw [rootsZ, sum_toFinset_of_nodup _ (roots_nodup_of_irred R hR)]
  rfl

/-- `psiBlockNF`'s local trace. -/
def trQv (P : CompPoly.Extension.ExtensionParams ℚ) (Ri : PQ) (x : NF P) : ℚ :=
  let di := Ri.natDegree
  let psRi := psGen id ((List.range (di + 1)).map fun k => Ri.coeff k).toArray di di
  ((List.range di).map fun k => (if h : k < P.d then x.coord ⟨k, h⟩ else 0) * psRi[k]!).sum

/-- `psGen`'s power sums of a monic `R` over ℚ, in `Ck`. -/
lemma psGen_Q_cast (R : PQ) (hm : R.leadingCoeff = 1) (N k : ℕ) (hk : k < N) :
    (((psGen id ((List.range (R.natDegree + 1)).map fun i => R.coeff i).toArray R.natDegree N)[k]! : ℚ) : Ck) =
      psumR ((tp R).map (algebraMap ℚ Ck)) k := by
  let _ : Inhabited Ck := ⟨0⟩
  set a : Array ℚ := ((List.range (R.natDegree + 1)).map fun i => R.coeff i).toArray
  have hsize : R.natDegree < a.size := by simp [a]
  have h1 := psGen_map (algebraMap ℚ Ck) id a R.natDegree hsize N k hk
  rw [eq_ratCast] at h1
  rw [← h1]
  have hfun : (fun q : ℚ => algebraMap ℚ Ck (id q)) = fun q : ℚ => (q : Ck) := funext fun q => eq_ratCast _ q
  rw [hfun]
  have hmon : (tp R).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hm]
  refine psGen_get _ (hmon.map _) (IsAlgClosed.splits _) _ R.natDegree
    (by rw [natDegree_map, CPolynomial.natDegree_toPoly]) (fun i hi => ?_) N k hk
  rw [getElem!_pos (a.map _) i (by simp [a]; omega), Array.getElem_map]
  simp only [a, coeff_map, List.getElem_toArray, List.getElem_map, List.getElem_range, eq_ratCast]
  exact congrArg _ (CPolynomial.coeff_toPoly R i)

/-- **`trQ` is the sum over the embeddings.** -/
theorem trQ_eq (P : CompPoly.Extension.ExtensionParams ℚ) (Ri : PQ) (hd : P.d = Ri.natDegree)
    (hm : Ri.leadingCoeff = 1) (hirr : Irreducible (tp Ri)) (x : NF P) :
    ((trQv P Ri x : ℚ) : Ck) = ∑ ρ ∈ rootsZ Ck Ri, tauV P ρ x := by
  set f := (tp Ri).map (algebraMap ℚ Ck)
  have hL : ((trQv P Ri x : ℚ) : Ck) = ∑ k ∈ Finset.range Ri.natDegree,
      (((if h : k < P.d then x.coord ⟨k, h⟩ else 0 : ℚ)) : Ck) * psumR f k := by
    unfold trQv
    rw [Rat.cast_list_sum, List.map_map, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Function.comp_apply, Rat.cast_mul]
    rw [psGen_Q_cast Ri hm Ri.natDegree k (Finset.mem_range.1 hk)]
  rw [hL]
  simp only [tauV]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_rootsZ_pow Ri hirr]
  rw [← hd, ← Fin.sum_univ_eq_sum_range (fun k => (((if h : k < P.d then x.coord ⟨k, h⟩ else 0 : ℚ)) : Ck) *
    psumR f k) P.d]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [i.isLt, ↓reduceDIte]; rfl

end Risch.AlgC.M2
