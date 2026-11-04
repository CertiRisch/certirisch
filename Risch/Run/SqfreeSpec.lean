import Risch.Run.SplitWitSpec
import Risch.Run.ProducerSpec

/-!
# The squarefree part and the rest over `ℚ` (ADR 0005 P10c status 7, Appendix I v2 §5; M-4)
-/

namespace Risch.Run

open Polynomial

/-- **The squarefree part over `ℚ`** (Appendix I v2 §5, signed off). -/
theorem sqfreeQ_spec (R : Poly ℚ) (hR : R ≠ 0) :
    Squarefree (CompPoly.CPolynomial.toPoly (sqfreeQ R)) ∧
      (R.leadingCoeff = 1 → (sqfreeQ R).leadingCoeff = 1) ∧
      (R.eval 0 ≠ 0 → (sqfreeQ R).eval 0 ≠ 0) ∧ sqfreeQ R ∣ R ∧
      CompPoly.CPolynomial.toPoly R ∣ (CompPoly.CPolynomial.toPoly (sqfreeQ R)) ^ R.natDegree := by
  set g := CompPoly.CPolynomial.gcdU R (CompPoly.CPolynomial.derivative R) with hgdef
  have hR' : R.toPoly ≠ 0 := (CompPoly.CPolynomial.toPoly_eq_zero_iff R).not.mpr hR
  have hgP : g.toPoly = normalize (EuclideanDomain.gcd R.toPoly (derivative R.toPoly)) := by
    rw [hgdef, CompPoly.CPolynomial.gcdU_eq, CompPoly.CPolynomial.gcdMonic_toPoly_eq_normalize_gcd,
      CompPoly.CPolynomial.derivative_toPoly]
  have hga : Associated g.toPoly (EuclideanDomain.gcd R.toPoly (derivative R.toPoly)) := by
    rw [hgP]; exact normalize_associated _
  have hsP : (sqfreeQ R).toPoly = R.toPoly / g.toPoly := toPoly_divR _ _
  have hg0 : g.toPoly ≠ 0 := fun h => hR' (EuclideanDomain.gcd_eq_zero_iff.mp
    ((associated_zero_iff_eq_zero _).mp (h ▸ hga).symm)).1
  have hgR : g.toPoly ∣ R.toPoly := hga.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
  have hRsg : R.toPoly = (sqfreeQ R).toPoly * g.toPoly := by
    rw [hsP, mul_comm, EuclideanDomain.mul_div_cancel' hg0 hgR]
  have hsq : Squarefree (sqfreeQ R).toPoly := hsP ▸ squarefree_div_gcd_derivative _ hR' hga
  have hs0 : (sqfreeQ R).toPoly ≠ 0 := hsq.ne_zero
  refine ⟨hsq, fun hm => ?_, fun h0 => ?_, ⟨g, CompPoly.CPolynomial.toPoly_injective (by
    rw [CompPoly.CPolynomial.toPoly_mul]; exact hRsg)⟩, ?_⟩
  · -- `g` is monic (normalized), so the quotient of a monic is monic
    have hgm : g.toPoly.Monic := by
      rw [hgP]; exact Polynomial.monic_normalize (fun h => hg0 (by rw [hgP, h, normalize_zero]))
    have hRm : R.toPoly.Monic := by
      rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hm
    rw [CompPoly.CPolynomial.leadingCoeff_toPoly]
    have := congrArg Polynomial.leadingCoeff hRsg
    rw [Polynomial.leadingCoeff_mul, hgm.leadingCoeff, mul_one, hRm.leadingCoeff] at this
    exact this.symm
  · intro hs
    apply h0
    rw [CompPoly.CPolynomial.eval_toPoly] at hs ⊢
    rw [hRsg, Polynomial.eval_mul, hs, zero_mul]
  · rw [CompPoly.CPolynomial.natDegree_toPoly]
    exact dvd_pow_natDegree_of_forall_dvd hR' hs0 fun π hπ hπd =>
      hsP ▸ dvd_div_gcd_derivative _ hR' hga hπ hπd

/-- `linQ` on representatives is the product of the linear factors. -/
theorem toPoly_linQ (rts : List ℚ) :
    (linQ rts).toPoly = (rts.map fun c => X - Polynomial.C c).prod := by
  induction rts with
  | nil => simp [linQ, CompPoly.CPolynomial.toPoly_one]
  | cons c l ih =>
    simp only [linQ, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [CompPoly.CPolynomial.toPoly_mul, ih, CompPoly.CPolynomial.toPoly_sub,
      CompPoly.CPolynomial.X_toPoly, CompPoly.CPolynomial.C_toPoly, mul_comm]

/-- **The rest after the rational roots** (Appendix I v2 §5, signed off; M-4: `rest` is monic,
the `hR` of `rootSumsB_prod` at the call). -/
theorem restQ_spec (Rq : Poly ℚ) (hm : Rq.leadingCoeff = 1)
    (hsq : Squarefree (CompPoly.CPolynomial.toPoly Rq)) :
    (restQ Rq).leadingCoeff = 1 ∧ Squarefree (CompPoly.CPolynomial.toPoly (restQ Rq)) ∧
      (Rq.eval 0 ≠ 0 → (restQ Rq).eval 0 ≠ 0) ∧
      linQ (Poly.fastRationalRoots Rq) * restQ Rq = Rq := by
  have hnd := Poly.nodup_fastRationalRoots Rq
  have hmem : ∀ r ∈ Poly.fastRationalRoots Rq, Rq.toPoly.eval r = 0 :=
    fun r h => Poly.mem_fastRationalRoots h
  unfold restQ
  generalize Poly.fastRationalRoots Rq = rts at hnd hmem ⊢
  have hRm : Rq.toPoly.Monic := by
    rw [Polynomial.Monic, ← CompPoly.CPolynomial.leadingCoeff_toPoly]; exact hm
  have hR0 : Rq.toPoly ≠ 0 := hRm.ne_zero
  have hle : (rts : Multiset ℚ) ≤ Rq.toPoly.roots := by
    rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnd)]
    intro r hr
    exact (Polynomial.mem_roots hR0).mpr (hmem r hr)
  have hlin : (linQ rts).toPoly ∣ Rq.toPoly := by
    rw [toPoly_linQ]
    have := (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map (f := fun a => X - Polynomial.C a)
      hle)).trans (Polynomial.prod_multiset_X_sub_C_dvd Rq.toPoly)
    simpa using this
  have hlinm : (linQ rts).toPoly.Monic := by
    rw [toPoly_linQ]
    have := Polynomial.monic_multiset_prod_of_monic (rts : Multiset ℚ) (fun c => X - Polynomial.C c)
      fun c _ => Polynomial.monic_X_sub_C c
    simpa using this
  have heq : linQ rts * CompPoly.CPolynomial.divR Rq (linQ rts) = Rq :=
    (eq_mul_divR_of_dvd hlin).symm
  have hP : Rq.toPoly = (linQ rts).toPoly * (CompPoly.CPolynomial.divR Rq (linQ rts)).toPoly := by
    rw [← CompPoly.CPolynomial.toPoly_mul, heq]
  refine ⟨?_, hsq.squarefree_of_dvd ⟨_, by rw [hP, mul_comm]⟩, fun h0 hs => h0 ?_, heq⟩
  · rw [CompPoly.CPolynomial.leadingCoeff_toPoly]
    have := congrArg Polynomial.leadingCoeff hP
    rw [Polynomial.leadingCoeff_mul, hlinm.leadingCoeff, one_mul, hRm.leadingCoeff] at this
    exact this.symm
  · rw [CompPoly.CPolynomial.eval_toPoly] at hs ⊢
    rw [hP, Polynomial.eval_mul, hs, mul_zero]

end Risch.Run
