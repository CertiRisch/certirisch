import Risch.AlgC.M2.RB.PsiFactor

/-!
# ADR 0058 part B, stage B2: one block's contribution to a row of the trace equations

`blockRow blk c dᵢ l = Σ_{mk < dᵢ²} blk[mk][l]·coeff_{mk/dᵢ}(c_{mk % dᵢ})` is what block `i` adds to row
`(j, l)` of `psiSystem` against `psiVec`. For a nonlinear `Rᵢ` it is, in `Ck`,
`Σ_{R_j(β)=0} βˡ·Σ_{Rᵢ(ρ)=0} ψᵢ^{(ρ)}(π_ρ(β))` (`blockRow_NF`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField Risch.GC Risch.GCInt

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]
variable (ρ : Ck) (hρ : aeval ρ P.poly = 0)

/-- `mk ↦ (mk % d, mk / d)` reindexes `range (d·d)` as `range d × range d`. -/
lemma sum_range_sq {M : Type*} [AddCommMonoid M] (d : ℕ) (F : ℕ → ℕ → M) :
    ∑ mk ∈ Finset.range (d * d), F (mk % d) (mk / d) = ∑ k ∈ Finset.range d, ∑ m ∈ Finset.range d, F k m := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun mk => (mk % d, mk / d)) (fun km => km.2 * d + km.1) ?_ ?_ ?_ ?_ ?_
  · intro mk hmk
    simp only [Finset.mem_range] at hmk
    have hd : 0 < d := by rcases Nat.eq_zero_or_pos d with h | h <;> simp_all
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hd, Nat.div_lt_of_lt_mul hmk⟩
  · intro km hkm
    simp only [Finset.mem_product, Finset.mem_range] at hkm
    simp only [Finset.mem_range]; nlinarith
  · intro mk _; simp only; exact Nat.div_add_mod' mk d
  · intro km hkm
    simp only [Finset.mem_product, Finset.mem_range] at hkm
    ext
    · simp [Nat.add_mod, Nat.mod_eq_of_lt hkm.1]
    · simp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hkm.1, zero_add]
  · intro mk _; rfl

lemma embAt_ofCPoly_sum (c : PQ) (hc : c.natDegree < P.d) :
    embAt P ρ hρ (NF.ofCPoly c) = ∑ m ∈ Finset.range P.d, (c.coeff m : Ck) * ρ ^ m := by
  rw [embAt_ofCPoly, cval, eval₂_eq_sum_range' (algebraMap ℚ Ck) (n := P.d)
    (by rw [← CPolynomial.natDegree_toPoly]; exact hc)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eq_ratCast, ← CPolynomial.coeff_toPoly]

/-- `τ_ρ(ψ(y))` as the double sum the block entries use. -/
lemma embAt_psiNF_sum (c : List PQ) (hc : ∀ k < P.d, (c.getD k 0).natDegree < P.d) (y : NF P) :
    embAt P ρ hρ (psiNF P c y) = ∑ mk ∈ Finset.range (P.d * P.d),
      (coordK P y (mk % P.d) : Ck) * ((c.getD (mk % P.d) 0).coeff (mk / P.d) : Ck) * ρ ^ (mk / P.d) := by
  rw [psiNF, map_sum, sum_range_sq P.d (fun k m =>
    (coordK P y k : Ck) * ((c.getD k 0).coeff m : Ck) * ρ ^ m)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [map_mul, embAt_ofCPoly_sum P ρ hρ _ (hc k (Finset.mem_range.1 hk)), embAt_ofRat, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

/-- `psiBlockNF`'s power sums of a factor `S` (`ts`), seen at `ρ`, are the power sums of `τ_ρ(S)`'s roots. -/
lemma sum_rootsS_pow (S : Poly (NF P)) (hlc : S.leadingCoeff = 1) (hirr : Irreducible (tp S))
    (dj l : ℕ) (hl : l < dj) :
    ∑ β ∈ rootsS P ρ hρ S, β ^ l = embAt P ρ hρ ((psGen NF.ofRat
      ((List.range (S.natDegree + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray S.natDegree dj)[l]!) := by
  classical
  let _ : Inhabited Ck := ⟨0⟩
  set a : Array (NF P) := ((List.range (S.natDegree + 1)).map fun k => S.coeff k * S.leadingCoeff⁻¹).toArray
  set f := (tp S).map (embAt P ρ hρ)
  have hmon : (tp S).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  have hnd : f.roots.Nodup := nodup_roots (hirr.separable.map)
  have hsize : S.natDegree < a.size := by simp [a]
  rw [← psGen_map (embAt P ρ hρ) NF.ofRat a S.natDegree hsize dj l hl]
  have hfun : (fun q : ℚ => embAt P ρ hρ (NF.ofRat q)) = fun q : ℚ => (q : Ck) :=
    funext fun q => embAt_ofRat P ρ hρ q
  rw [hfun, psGen_get f (hmon.map _) (IsAlgClosed.splits _) (a.map (embAt P ρ hρ)) S.natDegree
    (by rw [natDegree_map, CPolynomial.natDegree_toPoly]) (fun k hk => ?_) dj l hl]
  · rw [rootsS, sum_toFinset_of_nodup _ hnd]; rfl
  · rw [getElem!_pos _ k (by simp [a]; omega), Array.getElem_map]
    simp only [a, List.getElem_toArray, List.getElem_map, List.getElem_range, hlc, inv_one, mul_one,
      f, coeff_map]
    rw [CPolynomial.coeff_toPoly]

end Risch.AlgC.M2
