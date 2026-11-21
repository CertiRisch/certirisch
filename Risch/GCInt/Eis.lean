import Risch.GCInt.Places

/-!
# ADR 0032 amendment B: Eisenstein gives absolute irreducibility (AB-S1)

`checkEis` (AB-D1, `Risch/GCInt/Defs.lean`) certifies that `f = Yⁿ + Σ aᵢ(x) Yⁱ` is Eisenstein at a
root of `π` over `Ck[x]`, for every algebraically closed `Ck` of characteristic `0`; with Gauss,
`f` is irreducible over `Ck(x)` (AB-S1). GI-S1 (`checkCurveG_absIrr`) uses it on its Eisenstein
branch. The proofs are the review's (`~/scratch/review-adr32B/a/RevS14.lean`, adopted by the lead's
decision of 2026-11-21).
-/

universe u

open Polynomial CompPoly

namespace Risch.GCInt

open Risch.GC

local notation "tp" => CPolynomial.toPoly

/-- A square of `X − α` dividing `T` kills `T′` at `α` (as `Risch.GCRoute.eval_derivative_of_sq_dvd`,
which this module cannot import). -/
lemma eval_derivative_of_sq_dvd' {K : Type*} [Field K] {T : K[X]} {α : K}
    (h : (X - Polynomial.C α) ^ 2 ∣ T) : (derivative T).eval α = 0 := by
  obtain ⟨Q, rfl⟩ := h
  simp [derivative_mul, derivative_pow]

/-- **AB-S1 (Eisenstein; ADR 0032 amendment B).** With `checkEis`, `f` is irreducible over `Ck(x)`
for every algebraically closed `Ck` of characteristic `0`. -/
theorem irreducible_of_checkEis (C : Curve) (w : EisW) (h : checkEis C w = true)
    (Ck : Type u) [Field Ck] [IsAlgClosed Ck] [CharZero Ck] :
    Irreducible (C.toPoly.map ((algebraMap (Polynomial Ck) (RatFunc Ck)).comp
      (Polynomial.mapRingHom (algebraMap ℚ Ck)))) := by
  unfold checkEis at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Curve.Valid, List.all_eq_true,
    List.mem_range, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hdeg, ⟨hn2, hlen⟩⟩, h0⟩, hmid⟩, hst⟩, huv⟩ := h
  set φ := algebraMap ℚ Ck with hφ
  have est : (tp w.s).map φ * (tp w.pi).map φ + (tp w.t).map φ * derivative ((tp w.pi).map φ)
      = 1 := by
    have := congrArg (fun q => (tp q).map φ) hst
    simpa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly,
      Polynomial.map_add, Polynomial.map_mul, derivative_map, CPolynomial.toPoly_one] using this
  have euv : (tp w.u).map φ * (tp w.pi).map φ + (tp w.v).map φ * (tp w.U).map φ = 1 := by
    have := congrArg (fun q => (tp q).map φ) huv
    simpa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, Polynomial.map_add, Polynomial.map_mul,
      CPolynomial.toPoly_one] using this
  have hdeg' : ((tp w.pi).map φ).degree ≠ 0 := by
    rw [degree_map_eq_of_injective φ.injective]
    intro h0'
    have h1 : (tp w.pi).natDegree = 0 := natDegree_eq_of_degree_eq_some h0'
    rw [← CPolynomial.natDegree_toPoly] at h1
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg'
  have hα0 : ((tp w.pi).map φ).eval α = 0 := hα
  have hπ' : (derivative ((tp w.pi).map φ)).eval α ≠ 0 := by
    intro hz
    have := congrArg (eval α) est
    rw [eval_add, eval_mul, eval_mul, hα0, hz, mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  have hU : ((tp w.U).map φ).eval α ≠ 0 := by
    intro hz
    have := congrArg (eval α) euv
    rw [eval_add, eval_mul, eval_mul, hα0, hz, mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  -- the polynomial over `Ck[x]`
  set F : Ck[X][X] := C.toPoly.map (Polynomial.mapRingHom φ) with hF
  have hmon : F.Monic := (toPoly_monic' C).map _
  have hdegF : F.natDegree = C.n := by rw [hF, (toPoly_monic' C).natDegree_map, toPoly_natDegree']
  have hcoeff : ∀ m, m < C.n → F.coeff m = (tp (lget C.low m)).map φ := by
    intro m hm
    rw [hF, coeff_map, coeff_toPoly_curve C hlen m, ite_eq_right (by omega : ¬ m = C.n)]
    rfl
  set P : Ideal Ck[X] := Ideal.span {X - Polynomial.C α} with hP
  have hPprime : P.IsPrime :=
    (Ideal.span_singleton_prime (X_sub_C_ne_zero α)).2 (irreducible_X_sub_C α).prime
  have hmemP : ∀ q : Ck[X], q.eval α = 0 → q ∈ P := fun q hq =>
    Ideal.mem_span_singleton.2 (dvd_iff_isRoot.2 hq)
  have ha0 : (tp (lget C.low 0)).map φ = (tp w.pi).map φ * (tp w.U).map φ := by
    rw [h0, CPolynomial.toPoly_mul, Polynomial.map_mul]
  have hE : F.IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmon.leadingCoeff]
      exact fun h1 => hPprime.ne_top ((Ideal.eq_top_iff_one P).2 h1)
    · intro m hm
      rw [hdegF] at hm
      rw [hcoeff m hm]
      apply hmemP
      rcases hmid m hm with hm0 | hmq
      · subst hm0; rw [ha0, eval_mul, hα0, zero_mul]
      · rw [hmq, CPolynomial.toPoly_mul, Polynomial.map_mul, eval_mul, hα0, zero_mul]
    · rw [hcoeff 0 (by omega), ha0, hP, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      intro hsq
      have hz := eval_derivative_of_sq_dvd' hsq
      rw [derivative_mul, eval_add, eval_mul, eval_mul, hα0, zero_mul, add_zero] at hz
      exact mul_ne_zero hπ' hU hz
  have hirr : Irreducible F :=
    hE.irreducible hPprime hmon.isPrimitive (by rw [hdegF]; omega)
  have := (hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc Ck)).1 hirr
  rwa [hF, Polynomial.map_map] at this

/-- The default witness (`π = 0`) fails `checkEis` on every curve (the review's `rev_default_fails`):
a certificate without a witness is checked as before the amendment. -/
theorem checkEis_default (C : Curve) : checkEis C default = false := by
  have : (default : EisW).pi.natDegree = 0 := rfl
  simp [checkEis, this]

/-! ## AB-S3, AB-S5: the amended `checkCurveG` (AB-D2) -/

/-- **AB-S3 (conservativity, rule 14; ADR 0032 amendment B).** Every certificate the curve check
accepts without a witness (every certificate before the amendment) is accepted whatever its
witness. -/
theorem checkCurveG_eis_irrel {inp : GInput} (c : GCert) (w : EisW)
    (h : checkCurveG inp { c with eis := default } = true) :
    checkCurveG inp { c with eis := w } = true := by
  simp only [checkCurveG, Bool.and_eq_true, Bool.or_eq_true, checkEis_default] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, Or.inl (h4.resolve_right Bool.false_ne_true)⟩, h5⟩

/-- **AB-S5 (the other conjuncts are unchanged; ADR 0032 amendment B).** The curve check implies
every conjunct but the residue degree, and one of the two certificates. -/
theorem checkCurveG_spec {inp : GInput} (c : GCert) (h : checkCurveG inp c = true) :
    checkIrr inp.C c.a c.irr = true ∧ checkSupp inp.C c.B c.mc c.Bi c.mci c.s = true ∧
      checkCover inp.C c.s c.cov = true ∧
      ((c.s.placeAt c.A).μ.natDegree = 1 ∨ checkEis inp.C c.eis = true) := by
  simp only [checkCurveG, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, h5, h4⟩

end Risch.GCInt
