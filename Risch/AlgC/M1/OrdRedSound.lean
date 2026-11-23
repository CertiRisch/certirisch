import Risch.AlgC.M1.OrdRedPrin

/-!
# ADR 0054 `ordRed`: soundness (M1-S10s)

Helpers: the reductions of monic integral polynomials are monic (`oRedP_monic`); evaluating a reduced
polynomial at a residue (`oEv_oRedP`); the computed inverse is an inverse at every root of `μ̄` when
`ȳ₀` vanishes at none (`oInv_spec`).
-/

namespace Risch.AlgC.M1

open Polynomial CompPoly Risch.GC Risch.G5 Valued

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

noncomputable local instance zmodAlgS : Algebra (ZMod p) 𝓀[𝕂] := Risch.JacK.zmodK.toAlgebra

lemma oRedQ_one : oRedQ p 1 = 1 := by simp [oRedQ]

/-- The reduction of a monic `p`-integral polynomial is monic of the same degree. -/
lemma oRedP_monic (a : PQ) (ha : (CPolynomial.toPoly a).Monic) :
    (CPolynomial.toPoly (oRedP p a)).Monic := by
  have hco : ∀ k, (CPolynomial.toPoly (oRedP p a)).coeff k =
      ((List.range (a.natDegree + 1)).map fun i => oRedQ p (a.coeff i)).getD k 0 :=
    fun k => Risch.JacK.tp_ofList _ k
  have hdeg : (CPolynomial.toPoly (oRedP p a)).natDegree ≤ a.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hco, List.getD_eq_default _ _ (by simp; exact_mod_cast hk)]
  apply monic_of_natDegree_le_of_coeff_eq_one a.natDegree hdeg
  rw [hco, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  have h1 : a.coeff a.natDegree = 1 := by
    rw [CPolynomial.coeff_toPoly, CPolynomial.natDegree_toPoly]; exact ha
  rw [h1, oRedQ_one]

/-- Evaluating a reduced polynomial at a residue. -/
lemma oEv_oRedP (a : PQ) (ha : polyInt p a = true) (θ : 𝓀[𝕂]) :
    oEv θ (oRedP p a) = (redPoly (p := p) (CPolynomial.toPoly a)).eval θ := by
  rw [oEv_apply, ← redP_spec a ha, eval_map, ← aeval_def]

/-- `normXgcd_bezout_one` over `𝔽_p`. -/
lemma normXgcd_bezout_one_F (a b : PF p)
    (h : IsCoprime (CPolynomial.toPoly a) (CPolynomial.toPoly b)) :
    (CPolynomial.normXgcd a b 0).2.1 * a + (CPolynomial.normXgcd a b 0).2.2 * b = 1 := by
  classical
  have h1 : (CPolynomial.normXgcd a b 0).1 = 1 := by
    rw [← CPolynomial.toPoly_inj, CPolynomial.normXgcd_fst_toPoly, CPolynomial.toPoly_one,
      normalize_eq_one]
    obtain ⟨u, v, huv⟩ := h
    refine isUnit_of_dvd_one ?_
    rw [← huv]
    exact dvd_add (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _)
      (dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right _ _) _)
  have hb := CPolynomial.normXgcd_bezout a b 0
  revert h1 hb
  rcases CPolynomial.normXgcd a b 0 with ⟨r, u, v⟩
  intro h1 hb
  simp only [CPolynomial.Bezout] at h1 hb ⊢
  rw [h1] at hb
  exact hb.symm

/-- **The computed inverse.** If `ȳ₀` vanishes at no root of `μ̄`, `oInv` inverts `n·ȳ₀^{n−1}` at every
root. -/
lemma oInv_spec (n : ℕ) (hnK : ((n : ℕ) : 𝓀[𝕂]) ≠ 0) (μ y₀ : PF p)
    (hμ : (CPolynomial.toPoly μ).Monic)
    (hroots : ∀ t : 𝓀[𝕂], oEv t μ = 0 → oEv t y₀ ≠ 0) (θ : 𝓀[𝕂]) (hθ : oEv θ μ = 0) :
    oEv θ (oInv p n μ y₀) * (n * oEv θ y₀ ^ (n - 1)) = 1 := by
  classical
  set u : PF p := CPolynomial.C (n : ZMod p) * y₀ ^ (n - 1) with hu
  have hφu : ∀ t : 𝓀[𝕂], oEv t u = n * oEv t y₀ ^ (n - 1) := fun t => by
    rw [hu, map_mul, map_pow, oEv_C, map_natCast]
  have hcop : IsCoprime (CPolynomial.toPoly u) (CPolynomial.toPoly μ) := by
    rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed (ZMod p) 𝓀[𝕂]]
    intro t
    by_cases ht : oEv t μ = 0
    · left
      have : aeval t (CPolynomial.toPoly u) = oEv t u := by rw [oEv_apply, aeval_def]
      rw [this, hφu]
      exact mul_ne_zero hnK (pow_ne_zero _ (hroots t ht))
    · right
      have : aeval t (CPolynomial.toPoly μ) = oEv t μ := by rw [oEv_apply, aeval_def]
      rw [this]; exact ht
  have hb := normXgcd_bezout_one_F u μ hcop
  have h : oEv θ (CPolynomial.normXgcd u μ 0).2.1 * oEv θ u +
      oEv θ (CPolynomial.normXgcd u μ 0).2.2 * oEv θ μ = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, hb, map_one]
  rw [hθ, mul_zero, add_zero] at h
  rw [oInv, φ_modByMonic _ μ _ hμ hθ, ← hφu]
  exact h

end Risch.AlgC.M1
