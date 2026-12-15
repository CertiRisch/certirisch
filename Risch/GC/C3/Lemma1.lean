import Risch.GC.C3.DerivC

/-!
# ADR 0065 C3-S2: Trager's Lemma [1] (p. 45), `E` is squarefree

* `rad_mul_deriv_mem`: `rad(E)·bᵢ′` is integral. At a prime over `π ∣ E`, `v(rad E) = exp(−e)` and
  `v(bᵢ′) ≤ v(bᵢ)·exp(e)` (S3's inequality); at a prime over `π ∤ E`, `E·bᵢ′ = Σ Mᵢₖ bₖ` is integral and `v(E) = 1`.
* **`squarefree_derivC_E`**: every reduced denominator divides `rad(E)` (coordinates on `B`), so `E ∣ rad(E)`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C3

open Polynomial Risch.GC CompPoly Risch.GCInt Risch.AlgC.M4.P3 IsDedekindDomain UniqueFactorizationMonoid
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3l (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis} {mc : MaxCert}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma val_ιA_le_one (P : HeightOneSpectrum (Risch.GC.K.OC C)) (q : ℚ[X]) :
    HeightOneSpectrum.valuation (FF C) P (ιA q) ≤ 1 := by
  rw [ιA_eq]; exact HeightOneSpectrum.valuation_le_one (K := FF C) P _

lemma val_le_one_of_mem (P : HeightOneSpectrum (Risch.GC.K.OC C)) {z : FF C} (hz : z ∈ Risch.GC.K.OC C) :
    HeightOneSpectrum.valuation (FF C) P z ≤ 1 :=
  HeightOneSpectrum.valuation_le_one (K := FF C) P ⟨z, hz⟩

/-- `rad(E)·bᵢ′` is integral. -/
lemma rad_mul_deriv_mem (hB : checkMax C B mc = true) {i : ℕ} (hi : i < C.n) :
    ιA (radical (tp (derivC C B).E)) * (bE C B i)′ ∈ Risch.GC.K.OC C := by
  classical
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  obtain ⟨hl, hn⟩ := hmax.order.valid
  obtain ⟨hE0, -, -⟩ := derivC_E_facts hmax
  set E := tp (derivC C B).E
  set D := radical E
  have hbO : bE C B i ∈ Risch.GC.K.OC C := bE_mem_OC hmax hspan ⟨i, hi⟩
  have hEb : ιA E * (bE C B i)′ ∈ Risch.GC.K.OC C := by
    rw [derivC_matId hmax hi]
    exact Subalgebra.sum_mem _ fun k hk => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (bE_mem_OC hmax hspan ⟨k, Finset.mem_range.1 hk⟩)
  have hall : ∀ P : HeightOneSpectrum (Risch.GC.K.OC C),
      HeightOneSpectrum.valuation (FF C) P (ιA D * (bE C B i)′) ≤ 1 := by
    intro P
    obtain ⟨π, -, hπi, hLO⟩ := exists_under P
    by_cases hb0 : bE C B i = 0
    · rw [hb0, Derivation.map_zero, mul_zero, map_zero]; exact zero_le'
    rw [map_mul]
    by_cases hπE : tp π ∣ E
    · have hπD : tp π ∣ D := (dvd_radical_iff hπi.prime.isRadical hE0).2 hπE
      obtain ⟨D₁, hD₁⟩ := hπD
      have hD₁π : ¬ tp π ∣ D₁ := by
        rintro ⟨D₂, rfl⟩
        have hsq : Squarefree D := squarefree_radical
        rw [hD₁, ← mul_assoc] at hsq
        exact hπi.not_isUnit (hsq.of_mul_left (tp π) dvd_rfl)
      have hvD : HeightOneSpectrum.valuation (FF C) P (ιA D) =
          WithZero.exp (-((P.asIdeal.ramificationIdx ℚ[X] : ℕ) : ℤ)) := by
        rw [hD₁, map_mul, map_mul, val_ιA_pi P hπi.ne_zero, val_ιA_one P hD₁π, mul_one]
      have hder := (val_deriv_core hn hl P (bE C B i) hb0).1
      have hb1 := val_le_one_of_mem P hbO
      rw [hvD]
      calc WithZero.exp (-((P.asIdeal.ramificationIdx ℚ[X] : ℕ) : ℤ)) *
            HeightOneSpectrum.valuation (FF C) P (bE C B i)′
          ≤ WithZero.exp (-((P.asIdeal.ramificationIdx ℚ[X] : ℕ) : ℤ)) *
            (HeightOneSpectrum.valuation (FF C) P (bE C B i) *
              WithZero.exp ((P.asIdeal.ramificationIdx ℚ[X] : ℕ) : ℤ)) := mul_le_mul_right hder _
        _ = HeightOneSpectrum.valuation (FF C) P (bE C B i) := by
            rw [mul_comm, mul_assoc, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero, mul_one]
        _ ≤ 1 := hb1
    · have hvE := val_ιA_one P hπE
      have h1 := val_le_one_of_mem P hEb
      rw [map_mul, hvE, one_mul] at h1
      calc HeightOneSpectrum.valuation (FF C) P (ιA D) * HeightOneSpectrum.valuation (FF C) P (bE C B i)′
          ≤ 1 * 1 := mul_le_mul' (val_ιA_le_one P D) h1
        _ = 1 := one_mul 1
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Risch.GC.K.OC C) (FF C) _ hall
  rw [← hr]; exact r.2

/-- **C3-S2 (Trager, Lemma [1], p. 45).** Its `E` is squarefree. -/
theorem squarefree_derivC_E (hB : checkMax C B mc = true) : Squarefree (tp (derivC C B).E) := by
  classical
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨hE0, hEd, hmin⟩ := derivC_E_facts hmax
  set E := tp (derivC C B).E
  set D := radical E
  have hιE : ιA E ≠ 0 := fun h => hE0 ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
  refine Squarefree.squarefree_of_dvd (hmin D fun j hj k hk => ?_) squarefree_radical
  obtain ⟨hc2, -, hcop⟩ := coord_facts hmax hj k
  -- coordinates of `D·bⱼ′`
  obtain ⟨u, -, hu⟩ := Risch.GC.K.exists_coords hB _ (rad_mul_deriv_mem hB hj)
  have hM := derivC_matId hmax hj
  have hsum : ∑ l : Fin C.n, (algebraMap ℚ[X] (RatFunc ℚ) (E * tp (lget u l) - D * tp (mget (derivC C B).M j l))) •
      bE C B l = 0 := by
    have h1 : ιA E * (ιA D * (bE C B j)′) = ιA D * (ιA E * (bE C B j)′) := by ring
    rw [← hu, hM] at h1
    simp only [Risch.GC.K.vecL, Risch.GC.K.bv, Finset.mul_sum] at h1
    rw [← Fin.sum_univ_eq_sum_range (fun l => ιA D * (ιA (tp (mget (derivC C B).M j l)) * bE C B l))] at h1
    simp only [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, map_sub, map_mul, sub_mul,
      Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    convert h1 using 1 <;> refine Finset.sum_congr rfl fun l _ => ?_
    · simp only [Algebra.smul_def, mul_assoc]; rfl
    · ring
  have hl := (Fintype.linearIndependent_iff.1 (Risch.GC.K.bE_indep_of C hmax)) _ hsum ⟨k, hk⟩
  rw [map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ)), sub_eq_zero] at hl
  have hMc : tp (mget (derivC C B).M j k) * tp (coord C B j k).2 = tp (coord C B j k).1 * E := by
    rw [mget_derivC hj hk, Risch.Poly.toPoly_div', CPolynomial.toPoly_mul, mul_comm]
    exact EuclideanDomain.mul_div_cancel' hc2 (dvd_mul_of_dvd_right (hEd j hj k hk) _)
  have h2 : tp (lget u k) * tp (coord C B j k).2 = D * tp (coord C B j k).1 := by
    apply mul_left_cancel₀ hE0
    calc E * (tp (lget u k) * tp (coord C B j k).2) = D * tp (mget (derivC C B).M j k) * tp (coord C B j k).2 := by
          rw [← mul_assoc, hl]
      _ = E * (D * tp (coord C B j k).1) := by rw [mul_assoc, hMc]; ring
  exact hcop.symm.dvd_of_dvd_mul_right ⟨tp (lget u k), by rw [← h2]; ring⟩

end Risch.GC.C3
