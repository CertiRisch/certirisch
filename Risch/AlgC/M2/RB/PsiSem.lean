import Risch.AlgC.M2.RB.NFEmb

/-!
# ADR 0058 part B, stage B2: `coordAt` and `psiAt` on the image of `τ_ρ`

* `pow_coeffs_unique`: below `ρ`'s degree, `Σ aⱼ ρʲ` determines the `aⱼ`;
* `coordAt_embAt`: `coordAt d ρ (τ_ρ y) k` is `y`'s `k`-th coordinate;
* `psiAt_embAt`: `psiAt c d ρ (τ_ρ y) = τ_ρ(ψ(y))`, `ψ(y) = Σₖ cₖ·coordₖ(y)` in `NF P`.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M2

open Polynomial CompPoly Risch.NumField Risch.GC

variable {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]

/-- Below `ρ`'s degree over ℚ, the coefficients of `Σ aⱼ ρʲ` are unique. -/
lemma pow_coeffs_unique (ρ : Ck) (d : ℕ) (hd : d ≤ (minpoly ℚ ρ).natDegree) (hint : IsIntegral ℚ ρ)
    (a b : Fin d → ℚ) (h : ∑ j, (a j : Ck) * ρ ^ (j : ℕ) = ∑ j, (b j : Ck) * ρ ^ (j : ℕ)) : a = b := by
  set q : ℚ[X] := ∑ j : Fin d, C (a j - b j) * X ^ (j : ℕ)
  have hq : aeval ρ q = 0 := by
    simp only [q, map_sum, map_mul, aeval_C, map_pow, aeval_X, map_sub, eq_ratCast, sub_mul,
      Finset.sum_sub_distrib, h, sub_self]
  have hq0 : q = 0 := by
    by_contra hne
    have h1 := minpoly.degree_le_of_ne_zero ℚ ρ hne hq
    have h2 : q.degree < d := by
      refine lt_of_le_of_lt (degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun j _ => ?_
      exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (WithBot.coe_lt_coe.mpr j.isLt)
    rw [degree_eq_natDegree (minpoly.ne_zero hint)] at h1
    exact absurd (lt_of_le_of_lt h1 h2) (not_lt.2 (by exact_mod_cast hd))
  funext j
  have := congrArg (fun p => p.coeff j) hq0
  simp only [q, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single j (fun i _ hij => by simp only [ite_eq_right_iff]; intro h; exact absurd (Fin.ext h.symm) hij)
    (by simp)] at this
  simp only [ite_true] at this
  linarith

variable (P : CompPoly.Extension.ExtensionParams ℚ) [Fact (Irreducible P.poly)]

lemma minpoly_of_root (ρ : Ck) (hρ : aeval ρ P.poly = 0) : minpoly ℚ ρ = P.poly :=
  (minpoly.eq_of_irreducible_of_monic Fact.out hρ P.monic_poly).symm

lemma natDegree_minpoly_root (ρ : Ck) (hρ : aeval ρ P.poly = 0) : (minpoly ℚ ρ).natDegree = P.d := by
  rw [minpoly_of_root P ρ hρ, Extension.ExtensionParams.natDegree_poly]

/-- `y`'s `k`-th coordinate (`0` past the degree). -/
def coordK (y : NF P) (k : ℕ) : ℚ := if hk : k < P.d then y.coord ⟨k, hk⟩ else 0

lemma coordAt_embAt (ρ : Ck) (hρ : aeval ρ P.poly = 0) (y : NF P) (k : ℕ) :
    coordAt P.d ρ (embAt P ρ hρ y) k = coordK P y k := by
  have hex : ∃ a : Fin P.d → ℚ, embAt P ρ hρ y = ∑ j, (a j : Ck) * ρ ^ (j : ℕ) :=
    ⟨y.coord, embAt_apply P ρ hρ y⟩
  have hint : IsIntegral ℚ ρ := ⟨P.poly, P.monic_poly, by rw [← aeval_def]; exact hρ⟩
  have hch : Classical.choose hex = y.coord :=
    pow_coeffs_unique ρ P.d (by rw [natDegree_minpoly_root P ρ hρ]) hint _ _
      ((Classical.choose_spec hex).symm.trans (embAt_apply P ρ hρ y))
  unfold coordAt coordK
  rw [dite_cond_eq_true (eq_true hex)]
  split_ifs with hk
  · rw [hch]
  · rfl

lemma embAt_ofCPoly (ρ : Ck) (hρ : aeval ρ P.poly = 0) (c : PQ) :
    embAt P ρ hρ (NF.ofCPoly c) = cval ρ c := by
  rw [embAt, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    equivAdjoinRoot_ofCPoly, AdjoinRoot.lift_mk]
  rfl

/-- The map `ψ` of a coefficient list, in `NF P`: `y ↦ Σₖ cₖ·coordₖ(y)`. -/
noncomputable def psiNF (c : List PQ) (y : NF P) : NF P :=
  ∑ k ∈ Finset.range P.d, NF.ofCPoly (c.getD k 0) * NF.ofRat (coordK P y k)

lemma psiAt_embAt (ρ : Ck) (hρ : aeval ρ P.poly = 0) (c : List PQ) (y : NF P) :
    psiAt c P.d ρ (embAt P ρ hρ y) = embAt P ρ hρ (psiNF P c y) := by
  rw [psiAt, psiNF, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordAt_embAt, map_mul, embAt_ofCPoly, embAt_ofRat]

end Risch.AlgC.M2
