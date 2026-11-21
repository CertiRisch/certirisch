import Risch.GCRoute.Run

/-!
# ADR 0045 (R1): GC-S5, Eisenstein's witness

A simple root `α` of `T ∈ K[X]` makes `Yⁿ − T` Eisenstein at `(X − α)`, so it is irreducible over
`K[X]` and, by Gauss's lemma (monic, hence primitive), over `K(X)`
(`irreducible_pow_sub_of_simple_root`). `checkDegGC`'s witnesses give such a root over every
algebraically closed `C` of characteristic `0`: a root `α` of `π`, simple by `s·π + t·π′ = 1`, with
`U(α) ≠ 0` by `u·π + v·U = 1` (GC-S5, `irreducible_of_checkDegGC`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly

namespace Risch.GCRoute

open Risch Risch.Route Risch.GC

local notation "tp" => CPolynomial.toPoly

/-- A square of `X − α` dividing `T` kills `T′` at `α`. -/
lemma eval_derivative_of_sq_dvd {K : Type*} [Field K] {T : K[X]} {α : K}
    (h : (X - C α) ^ 2 ∣ T) : (derivative T).eval α = 0 := by
  obtain ⟨Q, rfl⟩ := h
  simp [derivative_mul, derivative_pow]

/-- **Eisenstein at a simple root.** -/
theorem irreducible_pow_sub_of_simple_root {K : Type*} [Field K] {T : K[X]} {α : K} {n : ℕ}
    (hn : 1 ≤ n) (hroot : T.IsRoot α) (hsimple : ¬ (X - C α) ^ 2 ∣ T) :
    Irreducible ((X : (RatFunc K)[X]) ^ n - Polynomial.C (algebraMap K[X] (RatFunc K) T)) := by
  set f : K[X][X] := X ^ n - Polynomial.C T with hf
  have hn0 : n ≠ 0 := by omega
  have hmon : f.Monic := monic_X_pow_sub_C T hn0
  have hdeg : f.natDegree = n := natDegree_X_pow_sub_C
  set P : Ideal K[X] := Ideal.span {X - C α} with hP
  have hPprime : P.IsPrime :=
    (Ideal.span_singleton_prime (X_sub_C_ne_zero α)).2 (irreducible_X_sub_C α).prime
  have hdvd : X - C α ∣ T := dvd_iff_isRoot.2 hroot
  have hE : f.IsEisensteinAt P := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hmon.leadingCoeff]
      exact fun h1 => hPprime.ne_top ((Ideal.eq_top_iff_one P).2 h1)
    · intro m hm
      rw [hdeg] at hm
      have hT : T ∈ P := Ideal.mem_span_singleton.2 hdvd
      rw [hf, coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (by omega : ¬ m = n)]
      by_cases h0 : m = 0
      · rw [ite_eq_left h0, zero_sub]; exact P.neg_mem hT
      · rw [ite_eq_right h0, sub_zero]; exact P.zero_mem
    · rw [hf, coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (Ne.symm hn0), ite_eq_left rfl, zero_sub, hP,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
      exact hsimple
  have hirr : Irreducible f :=
    hE.irreducible hPprime hmon.isPrimitive (by rw [hdeg]; omega)
  have := (hmon.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).1 hirr
  simpa [hf, Polynomial.map_sub, Polynomial.map_pow] using this

/-- **GC-S5 (Eisenstein).** With `checkDegGC`, `wⁿ − T` is irreducible over `C(x)` for every
algebraically closed `C` of characteristic `0` (a simple root of `T`). -/
theorem irreducible_of_checkDegGC (p : XYProblem) (st : GCStored) (h : checkDegGC p st = true)
    (hn : 1 ≤ p.n) (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] :
    Irreducible ((X : (RatFunc C)[X]) ^ p.n -
      Polynomial.C (algebraMap C[X] (RatFunc C) ((CPolynomial.toPoly (curveT p)).map
        (algebraMap ℚ C)))) := by
  unfold checkDegGC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hdeg, hpu⟩, hst⟩, huv⟩ := h
  set φ := algebraMap ℚ C with hφ
  have eT : (tp (curveT p)).map φ = (tp st.pi).map φ * (tp st.U).map φ := by
    rw [← hpu, CPolynomial.toPoly_mul, Polynomial.map_mul]
  have est : (tp st.s).map φ * (tp st.pi).map φ + (tp st.t).map φ * derivative ((tp st.pi).map φ)
      = 1 := by
    have := congrArg (fun q => (tp q).map φ) hst
    simpa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, CPolynomial.derivative_toPoly,
      Polynomial.map_add, Polynomial.map_mul, derivative_map, CPolynomial.toPoly_one] using this
  have euv : (tp st.u).map φ * (tp st.pi).map φ + (tp st.v).map φ * (tp st.U).map φ = 1 := by
    have := congrArg (fun q => (tp q).map φ) huv
    simpa [CPolynomial.toPoly_add, CPolynomial.toPoly_mul, Polynomial.map_add, Polynomial.map_mul,
      CPolynomial.toPoly_one] using this
  have hdeg' : ((tp st.pi).map φ).degree ≠ 0 := by
    rw [degree_map_eq_of_injective φ.injective]
    intro h0
    have h1 : (tp st.pi).natDegree = 0 := natDegree_eq_of_degree_eq_some h0
    rw [← CPolynomial.natDegree_toPoly] at h1
    omega
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg'
  have hα0 : ((tp st.pi).map φ).eval α = 0 := hα
  have hπ' : (derivative ((tp st.pi).map φ)).eval α ≠ 0 := by
    intro h0
    have := congrArg (eval α) est
    rw [eval_add, eval_mul, eval_mul, hα0, h0, mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  have hU : ((tp st.U).map φ).eval α ≠ 0 := by
    intro h0
    have := congrArg (eval α) euv
    rw [eval_add, eval_mul, eval_mul, hα0, h0, mul_zero, mul_zero, add_zero, eval_one] at this
    exact zero_ne_one this
  refine irreducible_pow_sub_of_simple_root (α := α) hn ?_ ?_
  · rw [IsRoot.def, eT, eval_mul, hα0, zero_mul]
  · intro hsq
    have h0 := eval_derivative_of_sq_dvd hsq
    rw [eT, derivative_mul, eval_add, eval_mul, eval_mul, hα0, zero_mul, add_zero] at h0
    exact mul_ne_zero hπ' hU h0

end Risch.GCRoute
