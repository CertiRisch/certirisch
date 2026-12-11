import Risch.AlgC.M4.P7.LiftMemP

/-!
# ADR 0062 P7 (A2, step 11): `L(X) ≠ 0` once `deg X ≥ g` (Riemann over `K`)

Riemann's inequality on P over `K̄` (`riemann_P`, `k = K`) applied to the lift of `X` gives a nonzero
`v ∈ L_{K,q₀}(X_K̄)` once `deg X ≥ g`. Then `z = (Σ vₖyᵏ)/q₀` lies in `L(X)`: at each place `u`, a `K̄`-point over `u`,
moved to `𝕂` by an embedding `ι` extending `σ`, reads `v_u(z)` off the orders (the bridges, after scaling to integral
coordinates).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (PtK3 degK3 ordInfDatum)

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "Kb" => AlgebraicClosure K

/-- `cstK` commutes with mapping coefficients. -/
theorem cstK_map {T : Type} [Field T] (τ : K →+* T) (n : ℕ) (q : K[X]) :
    (fun k => (Risch.G5.cstK n q k).map τ) = Risch.G5.cstK n (q.map τ) := by
  funext k; simp only [Risch.G5.cstK]; split_ifs <;> simp

/-- **The pole bound** for Riemann's inequality. -/
theorem hpole_q₀ (hC : ClassPShape C) (hsq : (topF C.n C.toPoly).Separable)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K Kb)))) (Dv : Divisor C) (q₀ : K[X])
    (hq₀ : q₀ ≠ 0)
    (hq₀v : ∀ (v : HeightOneSpectrum (OC C)) (ξ η : Kb), OverPlσP (algebraMap K Kb) C (.inl v) (.inl (ξ, η)) →
      (Dv (.inl v)).toNat ≤ (q₀.map (algebraMap K Kb)).rootMultiplicity ξ) (ξ η : Kb)
    (h0 : evalAt (C.toPoly.map (mapRingHom (algebraMap K Kb))) ξ η = 0) :
    ((liftDivP C (algebraMap K Kb) Dv (.inl (ξ, η)) : ℤ) : WithTop ℤ) ≤
      ordP C.n (C.toPoly.map (mapRingHom (algebraMap K Kb))) (Risch.G5.cstK C.n (q₀.map (algebraMap K Kb)))
        (.inl (ξ, η)) := by
  classical
  have hn : 1 ≤ C.n := by have := hC.1; omega
  set τ := algebraMap K Kb
  set F := C.toPoly.map (mapRingHom τ)
  have hfin := finite_overτ C τ hC hsm
  have hfm : F.map (evalRingHom ξ) ≠ 0 := ((Risch.GC.K.toPoly_monic C).map _).map _ |>.ne_zero
  have hq0τ : q₀.map τ ≠ 0 := (Polynomial.map_ne_zero_iff τ.injective).2 hq₀
  have hord : ordP C.n F (Risch.G5.cstK C.n (q₀.map τ)) (.inl (ξ, η)) =
      (((q₀.map τ).rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η : ℕ) : WithTop ℤ) := by
    show Risch.G5.ofENat (ordAff F (bivOfVec _) ξ η) = _
    rw [bivOfVec_cstK C.n hn, ordAff_C F _ ξ η h0 (hsm.1 ξ η h0) hfm hq0τ, ← Nat.cast_mul]; rfl
  rw [hord]
  by_cases hover : ∃ v, OverPlσP τ C v (.inl (ξ, η))
  · obtain ⟨v, hv⟩ := hover
    rcases v with v | w
    · rw [liftDivP_apply_over C τ hfin Dv _ (.inl v) hv (fun u hu => place_uniqueτ C τ hC hsq hsm _ u _ hv hu)]
      have h1 := hq₀v v ξ η hv
      have hm1 : 1 ≤ (F.map (evalRingHom ξ)).rootMultiplicity η := (rootMultiplicity_pos hfm).2 h0
      have : (Dv (.inl v)) ≤ ((q₀.map τ).rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η : ℕ) := by
        have := Int.self_le_toNat (Dv (.inl v))
        have h2 : (q₀.map τ).rootMultiplicity ξ ≤ (q₀.map τ).rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η :=
          Nat.le_mul_of_pos_right _ hm1
        omega
      calc ((Dv (.inl v) : ℤ) : WithTop ℤ) ≤ ((((q₀.map τ).rootMultiplicity ξ * (F.map (evalRingHom ξ)).rootMultiplicity η : ℕ) : ℤ) : WithTop ℤ) :=
            WithTop.coe_le_coe.2 this
        _ = _ := by norm_cast
    · exact (show False from hv).elim
  · push Not at hover
    rw [liftDivP_apply_none C τ hfin Dv _ hover]
    simp

end Risch.AlgC.M4.P7
