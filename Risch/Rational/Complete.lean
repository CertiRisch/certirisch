import Risch.Rational.NoInternalError

/-!
# Completeness of `integrateRational` (provable form)

`integrateRational_complete`: if the resultant of the logarithmic part of `f`
splits over `ℚ`, the integrator returns `integral`. With soundness and
`integrateRational_ne_internalError` this gives `integrateRational_integral_iff`:
**`integrateRational` decides whether `logResultant f` splits over `ℚ`.**

This is not the statement "the roots of `R` are the residues" (Bronstein,
*Symbolic Integration I*, 2nd ed., Thm 2.4.1(i), p.47), which needs residues
at algebraic points; that moves to Phase 2 with task 12.
-/

namespace Risch

open CompPoly CPolynomial
open scoped Differential Risch

/-- `R = deflateRoots R roots · Q` with `Q` a product of linear factors over `ℚ`. -/
lemma deflateRoots_splits_factor : ∀ (roots : List ℚ) (p : Poly ℚ), toPoly p ≠ 0 →
    ∃ Q : Polynomial ℚ, toPoly p = toPoly (Poly.deflateRoots p roots) * Q ∧ Q.Splits := by
  intro roots
  induction roots with
  | nil => intro p _; exact ⟨1, by simp [Poly.deflateRoots], Polynomial.Splits.one⟩
  | cons a rest ih =>
    intro p hp
    set V : Poly ℚ := X - C a
    have hVp : toPoly V = Polynomial.X - Polynomial.C a := by
      rw [toPoly_sub, X_toPoly, C_toPoly]
    have hV : 0 < (toPoly V).natDegree := by rw [hVp, Polynomial.natDegree_X_sub_C]; omega
    obtain ⟨hprod, -⟩ := Poly.splitPow_spec V hV (p.natDegree + 1) p 0 hp
      (by rw [natDegree_toPoly]; omega)
    set p' := (Poly.splitPow V (p.natDegree + 1) p 0).1
    set k := (Poly.splitPow V (p.natDegree + 1) p 0).2
    rw [pow_zero, mul_one] at hprod
    have hp' : toPoly p' ≠ 0 := fun h0 => hp (by rw [hprod, h0, MulZeroClass.zero_mul])
    obtain ⟨Q, hQ, hQs⟩ := ih p' hp'
    have hdef : Poly.deflateRoots p (a :: rest) = Poly.deflateRoots p' rest := rfl
    refine ⟨Q * (Polynomial.X - Polynomial.C a) ^ k, ?_,
      hQs.mul ((Polynomial.Splits.X_sub_C a).pow k)⟩
    rw [hdef, hprod, hQ, hVp, mul_assoc]

/-- If `R` deflates to a constant, it splits. -/
lemma splits_of_deflateRoots_natDegree_eq_zero {R : Poly ℚ} {roots : List ℚ}
    (hR : toPoly R ≠ 0) (h : (Poly.deflateRoots R roots).natDegree = 0) :
    (toPoly R).Splits := by
  obtain ⟨Q, hQ, hQs⟩ := deflateRoots_splits_factor roots R hR
  rw [natDegree_toPoly] at h
  rw [hQ, Polynomial.eq_C_of_natDegree_eq_zero h]
  exact hQs.C_mul _

lemma logResultant_ne_zero (f : RatFn ℚ) : logResultant f.toRatFunc ≠ 0 := by
  obtain ⟨-, -, hcop, hD, -⟩ := decompose_spec f
  rw [logResultant_decompose]
  exact rtResultantMath_ne_zero hD (decompose_degree_lt f) hcop

/-- **Completeness of the rational integrator.** If the Rothstein–Trager
resultant of the logarithmic part of `f` splits over `ℚ` (all residues are
rational), `integrateRational f` returns `integral`. -/
theorem integrateRational_complete (f : RatFn ℚ) (h : (logResultant f.toRatFunc).Splits) :
    ∃ c, integrateRational f = .integral c := by
  have hs := integrateRational_sound f
  rcases hres : integrateRational f with c | p | _
  · exact ⟨c, rfl⟩
  · rw [hres] at hs
    obtain ⟨hdeg, hroots, hdvd⟩ := hs
    obtain ⟨a, ha⟩ := (h.of_dvd (logResultant_ne_zero f) hdvd).exists_eval_eq_zero
      (fun h0 => Nat.pos_iff_ne_zero.mp hdeg (Polynomial.natDegree_eq_of_degree_eq_some h0))
    exact absurd ha (hroots a)
  · exact absurd hres (integrateRational_ne_internalError f)

/-- An `integral` answer means the resultant splits: the integrator only
certifies when the resultant deflates to a constant over the rational roots
it found. -/
theorem logResultant_splits_of_integral {f : RatFn ℚ} {c : IntegralCert ℚ}
    (h : integrateRational f = .integral c) : (logResultant f.toRatFunc).Splits := by
  rw [logResultant_decompose]
  simp only [integrateRational] at h
  split_ifs at h with h1 h2 hm h3
  · apply Polynomial.Splits.of_natDegree_le_one
    have := natDegree_rtResultantMath_le (toPoly (decompose f).2.2.1)
      (toPoly (decompose f).2.2.2)
    rw [natDegree_toPoly] at h1
    omega
  · have hdeg := (decompose_spec f).2.2.2.2 h1
    rw [← Poly.toPoly_rtResultant _ _ hdeg]
    exact splits_of_deflateRoots_natDegree_eq_zero (rtResultant_toPoly_ne_zero f h1) h2
  · have hdeg := (decompose_spec f).2.2.2.2 h1
    rw [← Poly.toPoly_rtResultant _ _ hdeg]
    exact splits_of_deflateRoots_natDegree_eq_zero (rtResultant_toPoly_ne_zero f h1)
      (by rwa [deflateRoots_append])

/-- **`integrateRational` decides whether the logarithmic part's resultant
splits over `ℚ`**: it returns `integral` exactly when `logResultant f` splits. -/
theorem integrateRational_integral_iff (f : RatFn ℚ) :
    (∃ c, integrateRational f = .integral c) ↔ (logResultant f.toRatFunc).Splits :=
  ⟨fun ⟨_, h⟩ => logResultant_splits_of_integral h, integrateRational_complete f⟩

end Risch
