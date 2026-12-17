import Risch.GC.C6.C5b.BJ
import Risch.AlgC.M4.Step234a

/-!
# ADR 0065 C5b-2, amendment B, B2.3: `ψ ∈ J^{Nd}`

`J` is the intersection of the (finitely many) places `P ≠ A` over `x_A`. For each such `P`, `ψ = (x − x_A)^{Nd}·c₀φ`
lies in `P^{Nd}` (`x − x_A ∈ P`, `c₀` a unit, `φ` has no pole at `P` since `E ≥ 0` and `φ`'s only pole is `A`). In a
Dedekind domain the intersection of distinct prime powers is their product, so `⋂ P^{Nd} = J^{Nd}`.
-/

set_option linter.unusedSectionVars false

open Polynomial Risch.GC CompPoly IsDedekindDomain

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Classical

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

/-- The places over `x_A` other than `A`. -/
noncomputable def placesOver (xA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) :
    Finset (HeightOneSpectrum (Risch.GC.K.OC C)) :=
  (Ideal.finite_factors (I := Ideal.span {algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA)})
    (by
      rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      intro h0
      have := congrArg (fun w : Risch.GC.K.OC C => (w : FF C)) h0
      simp only [ZeroMemClass.coe_zero] at this
      change algebraMap (Polynomial K) (FF C) (X - Polynomial.C xA) = 0 at this
      exact X_sub_C_ne_zero xA ((map_eq_zero_iff _ (Risch.GC.KR.algebraMap_injective C)).1 this))).toFinset.erase vA

theorem mem_placesOver {xA : K} {vA P : HeightOneSpectrum (Risch.GC.K.OC C)} :
    P ∈ placesOver xA vA ↔
      algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ P.asIdeal ∧ P ≠ vA := by
  rw [placesOver, Finset.mem_erase, Set.Finite.mem_toFinset, Set.mem_setOf_eq, Ideal.dvd_iff_le,
    Ideal.span_singleton_le_iff_mem, and_comm]

/-- `J`: the intersection of the places over `x_A` other than `A`. -/
noncomputable def idealJ (xA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) : Ideal (Risch.GC.K.OC C) :=
  (placesOver xA vA).inf fun P => P.asIdeal

theorem mem_idealJ {xA : K} {vA : HeightOneSpectrum (Risch.GC.K.OC C)} {g : Risch.GC.K.OC C} :
    g ∈ idealJ xA vA ↔ ∀ P : HeightOneSpectrum (Risch.GC.K.OC C),
      algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ P.asIdeal → P ≠ vA → g ∈ P.asIdeal := by
  rw [idealJ, Submodule.mem_finsetInf]
  exact ⟨fun h P hx hP => h P (mem_placesOver.2 ⟨hx, hP⟩), fun h P hP => h P (mem_placesOver.1 hP).1
    (mem_placesOver.1 hP).2⟩

/-- `⋂ P^k = J^k` over the places in `placesOver`. -/
theorem mem_idealJ_pow {xA : K} {vA : HeightOneSpectrum (Risch.GC.K.OC C)} {g : Risch.GC.K.OC C} (k : ℕ)
    (h : ∀ P ∈ placesOver xA vA, g ∈ P.asIdeal ^ k) : g ∈ idealJ xA vA ^ k := by
  have hinj : ∀ᵉ (i ∈ placesOver xA vA) (j ∈ placesOver xA vA), i ≠ j → (id i : HeightOneSpectrum _) ≠ id j :=
    fun _ _ _ _ h => h
  have h1 := HeightOneSpectrum.inf_pow_eq_prod (placesOver xA vA) (fun _ => 1) id hinj
  have hk := HeightOneSpectrum.inf_pow_eq_prod (placesOver xA vA) (fun _ => k) id hinj
  simp only [id, pow_one] at h1 hk
  rw [idealJ, h1, ← Finset.prod_pow, ← hk, Submodule.mem_finsetInf]
  exact h

/-- `v(c) = 1` for a nonzero rational (M4's `val_const_fin`, for `K`'s own algebra instance). -/
theorem val_const (P : HeightOneSpectrum (Risch.GC.K.OC C)) (c : K) (hc : c ≠ 0) :
    P.valuation (FF C) (algebraMap K (FF C) c) = 1 :=
  Risch.AlgC.M4.val_const_fin C P c hc

/-- **B2.3, at one place**: `ψ ∈ P^{Nd}` for every place `P ≠ A` over `x_A`. -/
theorem psi_mem_pow (xA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E)
    (d N : ℕ) (φ : FF C) (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 φ)
    (c₀ : K) (hc₀ : c₀ ≠ 0) (z : Risch.GC.K.OC C)
    (hz : (z : FF C) = (xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ))
    (P : HeightOneSpectrum (Risch.GC.K.OC C)) (hP : P ∈ placesOver xA vA) : z ∈ P.asIdeal ^ (N * d) := by
  obtain ⟨hxP, hPA⟩ := mem_placesOver.1 hP
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := FF C)]
  change P.valuation (FF C) (z : FF C) ≤ _
  have hval := hφ.2 (Sum.inl P)
  change P.valuation (FF C) φ = _ at hval
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub,
    Risch.AlgC.M4.divisor_apply_ne _ _ _ _ _ _ (fun h => hPA (Sum.inl_injective h))] at hval
  have h1 : P.valuation (FF C) (xF C - algebraMap K (FF C) xA) ≤ WithZero.exp (-1) := by
    rw [xsub_eq, HeightOneSpectrum.valuation_of_algebraMap]
    have := (P.intValuation_le_pow_iff_mem _ 1).2 (by rw [pow_one]; exact hxP)
    simpa using this
  have hφ1 : P.valuation (FF C) φ ≤ 1 := by
    rw [hval, ← WithZero.exp_zero, WithZero.exp_le_exp]
    have : (0 : ℤ) ≤ N * E (Sum.inl P) := mul_nonneg (by positivity) (hE0 _)
    linarith
  rw [hz, map_mul, map_pow, map_mul, val_const P c₀ hc₀, one_mul]
  calc P.valuation (FF C) (xF C - algebraMap K (FF C) xA) ^ (N * d) * P.valuation (FF C) φ
      ≤ WithZero.exp (-1) ^ (N * d) * 1 := mul_le_mul' (pow_le_pow_left₀ zero_le h1 _) hφ1
    _ = WithZero.exp (-((N * d : ℕ) : ℤ)) := by
        rw [mul_one, ← WithZero.exp_nsmul]; congr 1; simp

/-- **B2.3**: `ψ ∈ J^{Nd}`. -/
theorem psi_mem_Jpow (xA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C)) (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E)
    (d N : ℕ) (φ : FF C) (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 φ)
    (c₀ : K) (hc₀ : c₀ ≠ 0) (z : Risch.GC.K.OC C)
    (hz : (z : FF C) = (xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ)) :
    z ∈ idealJ xA vA ^ (N * d) :=
  mem_idealJ_pow _ fun P hP => psi_mem_pow xA vA E hE0 d N φ hφ c₀ hc₀ z hz P hP

/-- `ψ ∈ v^{N·E(v)}` at every finite place (B3.5's input; at `v = A`, `(x − x_A)^{Nd}` cancels `φ`'s pole). -/
theorem psi_mem_vpow (xA : K) (vA : HeightOneSpectrum (Risch.GC.K.OC C))
    (hvA1 : algebraMap (Polynomial K) (Risch.GC.K.OC C) (X - Polynomial.C xA) ∈ vA.asIdeal)
    (E : Risch.GC.K.Divisor C) (hE0 : 0 ≤ E) (d N : ℕ) (φ : FF C)
    (hφ : Risch.GC.K.PrincipalRel C (N • (E - d • Finsupp.single (Sum.inl vA) 1)) 0 φ)
    (c₀ : K) (hc₀ : c₀ ≠ 0) (z : Risch.GC.K.OC C)
    (hz : (z : FF C) = (xF C - algebraMap K (FF C) xA) ^ (N * d) * (algebraMap K (FF C) c₀ * φ))
    (v : HeightOneSpectrum (Risch.GC.K.OC C)) : z ∈ v.asIdeal ^ (N * (E (Sum.inl v)).toNat) := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem, ← HeightOneSpectrum.valuation_of_algebraMap (K := FF C)]
  change v.valuation (FF C) (z : FF C) ≤ _
  have hval := hφ.2 (Sum.inl v)
  change v.valuation (FF C) φ = _ at hval
  rw [Finsupp.coe_zero, Pi.zero_apply, zero_sub] at hval
  have hEv : (0 : ℤ) ≤ E (Sum.inl v) := hE0 _
  have hcast : (((N * (E (Sum.inl v)).toNat : ℕ)) : ℤ) = N * E (Sum.inl v) := by
    push_cast; rw [Int.toNat_of_nonneg hEv]
  rw [hz, map_mul, map_pow, map_mul, val_const v c₀ hc₀, one_mul, hval]
  by_cases hv : v = vA
  · subst hv
    rw [Risch.AlgC.M4.divisor_apply_A]
    have h1 : v.valuation (FF C) (xF C - algebraMap K (FF C) xA) ≤ WithZero.exp (-1) := by
      rw [xsub_eq, HeightOneSpectrum.valuation_of_algebraMap]
      have := (v.intValuation_le_pow_iff_mem _ 1).2 (by rw [pow_one]; exact hvA1)
      simpa using this
    calc v.valuation (FF C) (xF C - algebraMap K (FF C) xA) ^ (N * d) * WithZero.exp (-(↑N * (E (Sum.inl v) - ↑d)))
        ≤ WithZero.exp (-1) ^ (N * d) * WithZero.exp (-(↑N * (E (Sum.inl v) - ↑d))) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le h1 _) _
      _ = WithZero.exp (-(((N * (E (Sum.inl v)).toNat : ℕ)) : ℤ)) := by
          rw [hcast, ← WithZero.exp_nsmul, ← WithZero.exp_add]; congr 1; ring
  · rw [Risch.AlgC.M4.divisor_apply_ne _ _ _ _ _ _ (fun h => hv (Sum.inl_injective h))]
    have h1 : v.valuation (FF C) (xF C - algebraMap K (FF C) xA) ≤ 1 := by
      rw [xsub_eq, HeightOneSpectrum.valuation_of_algebraMap]; exact v.intValuation_le_one _
    calc v.valuation (FF C) (xF C - algebraMap K (FF C) xA) ^ (N * d) * WithZero.exp (-(↑N * E (Sum.inl v)))
        ≤ 1 ^ (N * d) * WithZero.exp (-(↑N * E (Sum.inl v))) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le h1 _) _
      _ = WithZero.exp (-(((N * (E (Sum.inl v)).toNat : ℕ)) : ℤ)) := by rw [one_pow, one_mul, hcast]

end Risch.GC.C5b.OverK
