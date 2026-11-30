import Risch.AlgC.M2.RB.PsiFactor

/-!
# ADR 0058 part B, B3: `π_ρ` of a rational polynomial at a root of a factor over `Kᵢ` (M2-S19K)

`avgOver_poly_root`: for `S` monic irreducible over `NF P` and `β` a root of `τ_ρ(S)`,
`π_ρ(r(β)) = (Σ_{τ_ρ S(y)=0} r(y)) / deg S` for `r ∈ ℚ[X]` (the trace from `ℚ(ρ)(β)`, as a sum over
its `ℚ(ρ)`-embeddings, which are the roots of `τ_ρ(S)`: B2's `minpoly_factor`). `eq_embAt`: every
embedding of `NF P` is `τ_ρ` at `ρ` its image of the generator.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField IntermediateField

local notation "tp" => CPolynomial.toPoly

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

/-- Every embedding of `NF P` is some `τ_ρ`. -/
lemma eq_embAt (τ : NF P →+* Ck) (hρ : aeval (τ NF.gen) P.poly = 0) : τ = embAt P (τ NF.gen) hρ := by
  have h : τ.comp (NF.equivAdjoinRoot P).symm.toRingHom =
      AdjoinRoot.lift (algebraMap ℚ Ck) (τ NF.gen) (by rw [← aeval_def]; exact hρ) := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext_rat _ _) ?_
    rw [AdjoinRoot.lift_root, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      ← equivAdjoinRoot_gen, RingEquiv.symm_apply_apply]
  ext x
  rw [embAt, RingHom.comp_apply, ← h, RingHom.comp_apply]
  simp

variable (ρ : Ck) (hρ : aeval ρ P.poly = 0)

/-- **`π_ρ` of `r(β)`, `β` a root of an irreducible factor over `Kᵢ`.** -/
theorem avgOver_poly_root (S : Poly (NF P)) (hlc : S.leadingCoeff = 1) (hirr : Irreducible (tp S))
    (β : Ck) (hβ : ((tp S).map (embAt P ρ hρ)).eval β = 0) (r : ℚ[X]) :
    avgOver ρ (aeval β r) =
      (((tp S).map (embAt P ρ hρ)).roots.map fun y => aeval y r).sum / (S.natDegree : Ck) := by
  classical
  set K := adjoin ℚ {ρ}
  have hmin := minpoly_factor P ρ hρ S hlc hirr β hβ
  have hmon : (tp S).Monic := by rw [Monic, ← CPolynomial.leadingCoeff_toPoly, hlc]
  have hint : IsIntegral K β := by
    by_contra h
    have h0 := minpoly.eq_zero h
    rw [hmin] at h0
    exact (hmon.map _).ne_zero h0
  set M : IntermediateField K Ck := K⟮β⟯
  have hfin : FiniteDimensional K M := adjoin.finiteDimensional hint
  have hβM : β ∈ M := mem_adjoin_simple_self K β
  have hrat : ∀ q : ℚ, (q : Ck) ∈ M := fun q => by
    have := M.algebraMap_mem (q : K)
    rwa [map_ratCast] at this
  have hvM : aeval β r ∈ M := by
    rw [aeval_eq_sum_range]
    refine M.sum_mem fun i _ => ?_
    rw [Rat.smul_def]
    exact M.mul_mem (hrat _) (pow_mem hβM i)
  rw [avgOver_eq_trace ρ _ M hvM, trace_eq_sum_embeddings Ck, adjoin.finrank hint, hmin, natDegree_map,
    ← CPolynomial.natDegree_toPoly]
  congr 1
  set m := ((tp S).map (embAt P ρ hρ)).roots with hm
  have hcomp : (algebraMap K Ck).comp (embAtE P ρ hρ).toRingHom = embAt P ρ hρ := RingHom.ext fun y => rfl
  have haroots : (minpoly K β).aroots Ck = m := by
    rw [hmin, aroots, Polynomial.map_map, hcomp]
  have hnd : m.Nodup := nodup_roots (hirr.separable.map)
  let e : (M →ₐ[K] Ck) ≃ {x // x ∈ m.toFinset} :=
    (algHomAdjoinIntegralEquiv K hint).trans (Equiv.subtypeEquivRight fun x => by
      rw [haroots, Multiset.mem_toFinset])
  have hval : ∀ σ : M →ₐ[K] Ck, σ ⟨aeval β r, hvM⟩ = aeval (σ (AdjoinSimple.gen K β)) r := by
    intro σ
    have h1 : (⟨aeval β r, hvM⟩ : M) = ∑ i ∈ Finset.range (r.natDegree + 1),
        ((r.coeff i : ℚ) : M) * (AdjoinSimple.gen K β) ^ i := by
      apply Subtype.ext
      simp [aeval_eq_sum_range, Rat.smul_def]
    rw [h1, map_sum, aeval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, map_ratCast, Rat.smul_def]
  have hgen : ∀ σ : M →ₐ[K] Ck, σ (AdjoinSimple.gen K β) = (e σ : Ck) := by
    intro σ
    show σ _ = ((algHomAdjoinIntegralEquiv K hint) σ : Ck)
    conv_lhs => rw [← (algHomAdjoinIntegralEquiv K hint).symm_apply_apply σ]
    exact algHomAdjoinIntegralEquiv_symm_apply_gen K hint _
  rw [Fintype.sum_equiv e _ (fun x => aeval (x : Ck) r) (fun σ => by rw [hval, hgen])]
  rw [Finset.sum_coe_sort m.toFinset (fun x => aeval x r), Finset.sum_eq_multiset_sum,
    Multiset.toFinset_val, hnd.dedup]

end Risch.AlgC.M2
