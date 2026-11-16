import Risch.GCInt.Coords

/-!
# ADR 0032 stage GI4: GI-S5, steps E–G — descent to ADR 0029's `L(D)` over `ℚ`

* `descent_coeff`: if `Σ_s γ_s ρ_θ(c_s) = 0` at every root `θ ∈ Ck` of `μ`, with the `γ_s`
  `ℚ`-linearly independent, then every `c_s = 0` (the power basis of `ℚ(θ)`, and a polynomial of
  degree `< deg μ` with `deg μ` roots).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly Module
open scoped Differential

namespace Risch.GCInt

open Risch.GC Risch.Hyp Risch.Hyp.Laurent

local notation "tp" => CPolynomial.toPoly

section Descent

variable {Ck : Type*} [Field Ck] [CharZero Ck]

/-- **Descent of a linear relation.** -/
lemma descent_coeff {μ : PQ} (hμ : (tp μ).Monic) {ι : Type*} [Fintype ι] (γ : ι → Ck)
    (hγ : LinearIndependent ℚ γ) (rts : Finset Ck) (hrts : ∀ θ ∈ rts, (tp μ).eval₂ (algebraMap ℚ Ck) θ = 0)
    (hcard : rts.card = (tp μ).natDegree) (c : ι → AdjoinRoot (tp μ))
    (h : ∀ θ (hθ : θ ∈ rts), ∑ s, γ s * AdjoinRoot.lift (algebraMap ℚ Ck) θ (hrts θ hθ) (c s) = 0) :
    ∀ s, c s = 0 := by
  classical
  set pb := AdjoinRoot.powerBasis' hμ
  set q : ι → Fin pb.dim → ℚ := fun s => pb.basis.repr (c s)
  have hc : ∀ s, c s = ∑ k, q s k • AdjoinRoot.root (tp μ) ^ (k : ℕ) := fun s => by
    conv_lhs => rw [← pb.basis.sum_repr (c s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  by_cases hd0 : pb.dim = 0
  · intro s
    rw [hc s]
    exact Finset.sum_eq_zero fun k _ => absurd k.2 (by omega)
  -- the polynomial `g = Σ_k (Σ_s γ_s q_sk) Xᵏ`
  set g : Ck[X] := ∑ k : Fin pb.dim, Polynomial.C (∑ s, γ s * (q s k : Ck)) * X ^ (k : ℕ)
  have hg : ∀ θ ∈ rts, g.eval θ = 0 := by
    intro θ hθ
    rw [← h θ hθ]
    simp only [g, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc s, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow, AdjoinRoot.lift_root, AdjoinRoot.algebraMap_eq,
      AdjoinRoot.lift_of]
    simp only [eq_ratCast]
    ring
  have hdeg : g.natDegree < Fintype.card rts := by
    rw [Fintype.card_coe, hcard, ← AdjoinRoot.powerBasis'_dim hμ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := pb.dim - 1) _ _ fun k _ => ?_) ?_
    · exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_pred_of_lt k.2)
    · show pb.dim - 1 < pb.dim
      omega
  have hg0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero g (f := fun θ : rts => (θ : Ck))
    Subtype.val_injective (fun θ => hg θ θ.2) hdeg
  -- read off the coefficients
  have hqk : ∀ k : Fin pb.dim, ∑ s, γ s * (q s k : Ck) = 0 := by
    intro k
    have := congrArg (Polynomial.coeff · k) hg0
    simp only [g, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
    rw [Finset.sum_eq_single k (fun b _ hb => if_neg (fun h => hb (Fin.ext h.symm)))
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl] at this
    exact this
  have hq0 : ∀ s k, q s k = 0 := by
    intro s k
    have := Fintype.linearIndependent_iff.1 hγ (fun s => q s k) (by
      rw [← hqk k]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Rat.smul_def, mul_comm])
    exact this s
  intro s
  rw [hc s]
  exact Finset.sum_eq_zero fun k _ => by rw [hq0, zero_smul]

end Descent

end Risch.GCInt
