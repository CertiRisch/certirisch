import Risch.AlgC.M4.P7.LiftPoleP

/-!
# ADR 0062 P7 (A2, step 10): helpers for `L(X) ≠ 0`

* `ordP_smul_C`: scaling a vector by a nonzero constant does not change its orders on the curve;
* `inRK_ne_zero`: a nonzero coordinate vector gives a nonzero function (the power basis of `FF C` over `K(x)`).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (PtK3 degK3 ordInfDatum)

namespace Risch.AlgC.M4.P7

section Scale

variable {E : Type} [Field E] {n : ℕ} (F : E[X][X])

theorem ordP_smul_C (hn : 1 ≤ n) (b : Fin n → E[X]) (c : E) (hc : c ≠ 0) (P : PtK3 E)
    (hon : onCurveP n F P) (hsm : ∀ ξ η, evalAt F ξ η = 0 → evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0)
    (hf : ∀ ξ, F.map (evalRingHom ξ) ≠ 0) :
    ordP n F (fun k => Polynomial.C c * b k) P = ordP n F b P := by
  rcases P with ⟨ξ, η⟩ | u
  · show Risch.G5.ofENat (ordAff F (bivOfVec _) ξ η) = Risch.G5.ofENat (ordAff F (bivOfVec _) ξ η)
    rw [bivOfVec_smul, ordAff_mul, ordAff_C F _ ξ η hon (hsm ξ η hon) (hf ξ) (Polynomial.C_ne_zero.2 hc),
      rootMultiplicity_C, Nat.cast_zero, zero_mul, zero_add]
  · show ordInfDatum _ _ u = ordInfDatum _ _ u
    rw [ordInf_smul n F u hn, ordInf_cstK n F u hn _ (Polynomial.C_ne_zero.2 hc), natDegree_C, Nat.cast_zero,
      neg_zero]
    simp

end Scale

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

theorem inRK_ne_zero (hC : ClassPShape C) (z : FF C) (b : Fin C.n → K[X]) (hz : InRK C z b) (hb : b ≠ 0) :
    z ≠ 0 := by
  classical
  intro h0
  apply hb
  have hm : C.toPolyK.Monic := (Risch.GC.K.toPoly_monic C).map _
  have hdeg : C.toPolyK.natDegree = C.n := Risch.GC.K.natDegree_toPolyK C hC.2.1
  set P : (RatFunc K)[X] := ∑ k : Fin C.n, Polynomial.C (algebraMap K[X] (RatFunc K) (b k)) * X ^ (k : ℕ) with hP
  have hPz : AdjoinRoot.mk C.toPolyK P = z := by
    rw [hz, hP, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]; rfl
  have hPdeg : P.natDegree < C.n := by
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := C.n - 1) fun k _ => ?_) (by have := hC.1; omega)
    exact (natDegree_C_mul_X_pow_le _ _).trans (by have := k.2; omega)
  have hP0 : P = 0 := by
    rw [h0, AdjoinRoot.mk_eq_zero] at hPz
    by_contra hne
    have := natDegree_le_of_dvd hPz hne
    omega
  funext k
  have := congrArg (fun Q : (RatFunc K)[X] => Q.coeff k) hP0
  simp only [hP, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single k (fun j _ hj => if_neg (fun h => hj (Fin.ext h.symm))) (by simp), if_pos rfl] at this
  exact (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).1 this

theorem place_uniqueτ {T : Type} [Field T] (τ : K →+* T) (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) (v v' : Place C)
    (P : PtK3 T) (h : OverPlσP τ C v P) (h' : OverPlσP τ C v' P) : v' = v := by
  rcases v with v | w <;> rcases v' with v' | w' <;> rcases P with ⟨ξ, η⟩ | u
  · exact congrArg Sum.inl (place_uniqueP C τ hsm v' v ξ η h' h)
  all_goals first | exact (show False from h).elim | exact (show False from h').elim | skip
  · have : Fact (Irreducible C.atInf.toPolyK) := ⟨Risch.GC.K.irreducible_atInf C⟩
    have h1 := (overPlσP_inf_iff_P τ C hC hsq w u).1 h
    have h2 := (overPlσP_inf_iff_P τ C hC hsq w' u).1 h'
    exact congrArg Sum.inr (Subtype.ext (place_uniqueP C.atInf τ (smoothProjP_atInf C hC hsq hsm) w'.1 w.1 0 u h2 h1))

theorem onCurve_of_over {T : Type} [Field T] (τ : K →+* T) (v : Place C) (P : PtK3 T) (h : OverPlσP τ C v P) :
    onCurveP C.n (C.toPoly.map (mapRingHom τ)) P := by
  rcases v with v | w <;> rcases P with ⟨ξ, η⟩ | u
  · exact h.1
  · exact (show False from h).elim
  · exact (show False from h).elim
  · exact h.1

end Risch.AlgC.M4.P7
