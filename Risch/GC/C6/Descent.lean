import Risch.AlgC.M2.RB.DescentK
import Risch.AlgC.M2.RB.RBNotElemAux2
import Risch.AlgC.M2.RB.PlaceOverK

/-!
# ADR 0065 C6b-P1: descent of `n·D` along `K ⊆ K′` (§23.2, pinned)

`descent_nsmul` (the stronger form, D-C6b-2): if `n • divBCK ι C C′ D` is principal over `K′`, then `n • D` is
principal over `K`. It is M2-S7K's `principal_of_baseChangeK` at `n • D`, through `divBCK_nsmul`
(`divBCK (N • E) = N • divBCK E`), with the field map and the places over each place of `C′` built as in
`Risch/AlgC/M4/P8/TorsExtPK.lean` (`exists_bcMapK`, `exists_place_overK`).

`descent_nsmul_deg` is the lead's literal form, `[K′:K]·n·D` principal over `K`, a corollary.
-/

open Risch.GC CompPoly

namespace Risch.GC.C6

/-- A multiple of a principal divisor is principal. -/
theorem principalRel_nsmul {K : Type} [Field K] [DecidableEq K] [CharZero K] {C : Curve K} [Fact (Irreducible C.toPolyK)]
    {E : Risch.GC.K.Divisor C} {a : FF C} (h : Risch.GC.K.PrincipalRel C E 0 a) (k : ℕ) :
    Risch.GC.K.PrincipalRel C (k • E) 0 (a ^ k) := by
  refine ⟨pow_ne_zero _ h.1, fun p => ?_⟩
  have hpow : ∀ m : ℕ, Risch.GC.K.Place.val C p (a ^ m) = Risch.GC.K.Place.val C p a ^ m := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero, Risch.GC.K.Place.val_one]
    | succ m ih => rw [pow_succ, Risch.GC.K.Place.val_mul, ih, pow_succ]
  rw [hpow, h.2 p, ← WithZero.exp_nsmul]
  congr 1
  simp only [Finsupp.coe_zero, Pi.zero_apply, zero_sub, Finsupp.smul_apply, nsmul_eq_mul, mul_neg]

/-- **C6b-P1.** If `n • divBCK ι C C′ D` is principal over `K′`, then `n • D` is principal over `K`. -/
theorem descent_nsmul {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K'] [CharZero K']
    (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K') (C : Curve K) [Fact (Irreducible C.toPolyK)]
    (C' : Curve K') [Fact (Irreducible C'.toPolyK)] (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι))
    (D : Risch.GC.K.Divisor C) (n : ℕ)
    (h : ∃ a, Risch.GC.K.PrincipalRel C' (n • Risch.AlgC.M2.divBCK ι C C' D) 0 a) :
    ∃ a, Risch.GC.K.PrincipalRel C (n • D) 0 a := by
  have hK' : Algebra.IsAlgebraic ℚ K' := Algebra.IsAlgebraic.of_finite ℚ K'
  obtain ⟨ιF, hx, hy, hc⟩ := Risch.AlgC.M2.exists_bcMapK ι C C' hC
  have hF : Risch.AlgC.M2.RelMapK ι C C' ιF := ⟨hx, hy, hc⟩
  have hcov := fun Q' => Risch.AlgC.M2.exists_place_overK hK' ι C C' hC ιF hx hy hc Q'
  refine Risch.AlgC.M2.principal_of_baseChangeK hK ι C C' hC (n • D) ?_
  rwa [Risch.AlgC.M2.divBCK_nsmul ι C C' ιF hF hcov]

/-- The lead's literal form: `[K′:K]·n·D` principal over `K`. -/
theorem descent_nsmul_deg {K K' : Type} [Field K] [DecidableEq K] [CharZero K] [Field K'] [DecidableEq K']
    [CharZero K'] (hK : Algebra.IsAlgebraic ℚ K) [FiniteDimensional ℚ K'] (ι : K →+* K') (C : Curve K)
    [Fact (Irreducible C.toPolyK)] (C' : Curve K') [Fact (Irreducible C'.toPolyK)]
    (hC : C'.n = C.n ∧ C'.low = C.low.map (CPolynomial.mapRingHom ι)) (D : Risch.GC.K.Divisor C) (n : ℕ)
    (h : ∃ a, Risch.GC.K.PrincipalRel C' (n • Risch.AlgC.M2.divBCK ι C C' D) 0 a) :
    letI : Algebra K K' := ι.toAlgebra
    ∃ a, Risch.GC.K.PrincipalRel C ((Module.finrank K K' * n) • D) 0 a := by
  let _ : Algebra K K' := ι.toAlgebra
  obtain ⟨a, ha⟩ := descent_nsmul hK ι C C' hC D n h
  refine ⟨a ^ Module.finrank K K', ?_⟩
  rw [mul_comm, mul_nsmul]
  exact principalRel_nsmul ha _

end Risch.GC.C6
