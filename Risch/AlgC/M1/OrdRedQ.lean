import Risch.AlgC.M1.OrdRedLocal

/-!
# ADR 0054 `ordRed`: the denominator `q̄ = Π π̄ᵢ^{aᵢ}`

Its degree (`natDegree_qBar`) and its root multiplicities: `aₖ` at a root of `π̄ₖ` (`rootMult_qBar`),
`0` off the fibres (`rootMult_qBar_off`).
-/

namespace Risch.AlgC.M1

open Polynomial Risch.GC Risch.G5 Valued

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

/-- The denominator for `N·D`. -/
noncomputable def qBar (s : WSupp) (m : Mults) (N : ℕ) : (𝓀[𝕂])[X] :=
  ∏ i : Fin s.fins.length,
    (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(i : ℕ)]).π)) ^ ((denExp s m N).getD i 0)

lemma natDegree_oRedP (a : PQ) (ha : (CompPoly.CPolynomial.toPoly a).Monic) :
    (CompPoly.CPolynomial.toPoly (oRedP p a)).natDegree = a.natDegree := by
  have hco : ∀ k, (CompPoly.CPolynomial.toPoly (oRedP p a)).coeff k =
      ((List.range (a.natDegree + 1)).map fun i => oRedQ p (a.coeff i)).getD k 0 :=
    fun k => Risch.JacK.tp_ofList _ k
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hco, List.getD_eq_default _ _ (by simp; exact_mod_cast hk)]
  · apply le_natDegree_of_ne_zero
    rw [hco, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    have h1 : a.coeff a.natDegree = 1 := by
      rw [CompPoly.CPolynomial.coeff_toPoly, CompPoly.CPolynomial.natDegree_toPoly]; exact ha
    rw [h1, oRedQ_one]
    exact one_ne_zero

variable (s : WSupp) (f : PQ) (hsep : SepRed p s f)
  (hπm : ∀ k : Fin s.fins.length, (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π).Monic)

include hsep hπm in
lemma redPoly_pi_monic (k : Fin s.fins.length) :
    (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).Monic ∧
      (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).natDegree =
        (s.fins[(k : ℕ)]).π.natDegree := by
  have hi := hsep.1 _ (List.getElem_mem k.2)
  rw [← redP_spec _ hi]
  refine ⟨(oRedP_monic _ (hπm k)).map _, ?_⟩
  rw [natDegree_map, natDegree_oRedP _ (hπm k)]

include hsep hπm in
lemma qBar_monic (m : Mults) (N : ℕ) : (qBar (p := p) s m N).Monic :=
  monic_prod_of_monic _ _ fun k _ => ((redPoly_pi_monic s f hsep hπm k).1).pow _

include hsep hπm in
lemma natDegree_qBar (m : Mults) (N : ℕ) :
    (qBar (p := p) s m N).natDegree = ((List.range s.fins.length).map fun i =>
      ((denExp s m N).getD i 0 * ((s.fins.getD i default).π.natDegree) : ℕ)).sum := by
  rw [qBar, natDegree_prod_of_monic _ _ fun k _ => ((redPoly_pi_monic s f hsep hπm k).1).pow _,
    ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [natDegree_pow, (redPoly_pi_monic s f hsep hπm k).2, List.getD_eq_getElem _ _ k.2]

include hsep hπm in
/-- At a root of `π̄ₖ`, `q̄` has multiplicity `aₖ`. -/
lemma rootMult_qBar (m : Mults) (N : ℕ) (k : Fin s.fins.length) (x : 𝓀[𝕂])
    (hx : (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x = 0) :
    (qBar (p := p) s m N).rootMultiplicity x = (denExp s m N).getD k 0 := by
  classical
  set g : Fin s.fins.length → (𝓀[𝕂])[X] := fun i =>
    redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(i : ℕ)]).π) with hg
  have hg0 : ∀ i, g i ≠ 0 := fun i => (redPoly_pi_monic s f hsep hπm i).1.ne_zero
  have hq0 : qBar (p := p) s m N ≠ 0 := (qBar_monic s f hsep hπm m N).ne_zero
  rw [← count_roots, qBar, roots_prod _ _ (by rw [← qBar]; exact hq0), Multiset.count_bind,
    ← Finset.sum_eq_multiset_sum, Finset.sum_eq_single k]
  · rw [roots_pow, Multiset.count_nsmul, count_roots]
    have h1 := rootMultiplicity_le_one_of_separable (sep_fibre s f hsep k).1 x
    have h2 : 0 < (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).rootMultiplicity x :=
      (rootMultiplicity_pos (hg0 k)).2 hx
    have : (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).rootMultiplicity x = 1 := by
      omega
    rw [this, mul_one]
  · intro i _ hik
    rw [roots_pow, Multiset.count_nsmul, count_roots, rootMultiplicity_eq_zero, mul_zero]
    intro hr
    obtain ⟨u, v, huv⟩ := (sep_fibre s f hsep k).2 i hik
    have := congrArg (eval x) huv
    rw [eval_add, eval_mul, eval_mul, hx, hr.eq_zero, mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  · simp

omit hsep hπm in
/-- Off the fibres, `q̄` does not vanish. -/
lemma rootMult_qBar_off (m : Mults) (N : ℕ) (x : 𝓀[𝕂])
    (hx : ∀ k : Fin s.fins.length,
      (redPoly (p := p) (CompPoly.CPolynomial.toPoly (s.fins[(k : ℕ)]).π)).eval x ≠ 0) :
    (qBar (p := p) s m N).rootMultiplicity x = 0 := by
  apply rootMultiplicity_eq_zero
  rw [IsRoot, qBar, eval_prod]
  exact Finset.prod_ne_zero_iff.2 fun k _ => by rw [eval_pow]; exact pow_ne_zero _ (hx k)

end Risch.AlgC.M1
