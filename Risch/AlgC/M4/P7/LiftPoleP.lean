import Risch.AlgC.M4.P7.LiftTransP

/-!
# ADR 0062 P7 (A2, step 9): clearing the poles of a divisor by a polynomial in `x`

`exists_q₀`: for a divisor `D` there is `q₀ ∈ K[x]`, `q₀ ≠ 0`, with `D(v) ≤ mult_ξ(q₀^τ)` at every point `(ξ, η)` over
every finite place `v`: the product of `π_v^{D(v)}` over the finite places in `D`'s support, `π_v ∈ v ∩ K[x]` nonzero
(the place lies over a nonzero prime of `K[x]`: `OC C` is integral over `K[x]`).
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC Risch.GC.K IsDedekindDomain Risch.G5.K Risch.AlgC.M4 Risch.AlgC.M4.P6
open Risch.AlgC.M3 (PtK3 degK3)

namespace Risch.AlgC.M4.P7

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)]

theorem exists_poly_mem (v : HeightOneSpectrum (OC C)) :
    ∃ π : K[X], π ≠ 0 ∧ algebraMap K[X] (OC C) π ∈ v.asIdeal := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
  have h := Ideal.under_ne_bot_of_integral_mem hx0 hx (integralClosure.isIntegral x)
  obtain ⟨π, hπ, hπ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨π, hπ0, hπ⟩

variable {T : Type} [Field T] (τ : K →+* T)

theorem root_of_over (hn : 1 ≤ C.n) (v : HeightOneSpectrum (OC C)) (π : K[X])
    (hπ : algebraMap K[X] (OC C) π ∈ v.asIdeal) (ξ η : T) (hP : OverPlσP τ C (.inl v) (.inl (ξ, η))) :
    π.eval₂ τ ξ = 0 := by
  have hz : InRK C (algebraMap K[X] (FF C) π) (Risch.G5.cstK C.n π) := by
    have := inRK_vecX C hn π
    rw [← IsScalarTower.algebraMap_apply] at this
    convert this using 1
    funext k
    simp [Risch.G5.cstK, vecX]
  have hlt : Place.val C (.inl v) (algebraMap K[X] (FF C) π) < 1 := by
    show v.valuation (FF C) _ < 1
    rw [show algebraMap K[X] (FF C) π = algebraMap (OC C) (FF C) (algebraMap K[X] (OC C) π) from rfl]
    exact (v.valuation_lt_one_iff_mem _).2 hπ
  have h := hP.2 _ _ hz hlt
  rw [evKσ, Finset.sum_eq_single ⟨0, hn⟩ (fun k _ hk => by
    rw [Risch.G5.cstK, if_neg (fun h => hk (Fin.ext h)), eval₂_zero, zero_mul]) (by simp)] at h
  simpa [Risch.G5.cstK] using h

theorem exists_q₀ (hn : 1 ≤ C.n) (Dv : Divisor C) :
    ∃ q₀ : K[X], q₀ ≠ 0 ∧ ∀ (v : HeightOneSpectrum (OC C)) (ξ η : T),
      OverPlσP τ C (.inl v) (.inl (ξ, η)) → (Dv (.inl v)).toNat ≤ (q₀.map τ).rootMultiplicity ξ := by
  classical
  choose π hπ0 hπ using exists_poly_mem C
  set S : Finset (HeightOneSpectrum (OC C)) := Dv.support.preimage Sum.inl Sum.inl_injective.injOn with hS
  set q₀ : K[X] := ∏ v ∈ S, π v ^ (Dv (.inl v)).toNat with hq₀
  have hq0 : q₀ ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hπ0 v)
  refine ⟨q₀, hq0, fun v ξ η hP => ?_⟩
  by_cases hv : v ∈ S
  · have hq0τ : q₀.map τ ≠ 0 := (Polynomial.map_ne_zero_iff τ.injective).2 hq0
    rw [le_rootMultiplicity_iff hq0τ]
    have hroot : (π v).eval₂ τ ξ = 0 := root_of_over C τ hn v (π v) (hπ v) ξ η hP
    have h1 : X - Polynomial.C ξ ∣ (π v).map τ := dvd_iff_isRoot.2 (by rw [IsRoot, eval_map]; exact hroot)
    calc (X - Polynomial.C ξ) ^ (Dv (.inl v)).toNat ∣ ((π v).map τ) ^ (Dv (.inl v)).toNat := pow_dvd_pow_of_dvd h1 _
      _ = (π v ^ (Dv (.inl v)).toNat).map τ := (Polynomial.map_pow _ _).symm
      _ ∣ q₀.map τ := Polynomial.map_dvd _ (Finset.dvd_prod_of_mem _ hv)
  · have : Dv (.inl v) = 0 := by
      by_contra h
      exact hv (Finset.mem_preimage.2 (Finsupp.mem_support_iff.2 h))
    rw [this]
    exact Nat.zero_le _

end Risch.AlgC.M4.P7
