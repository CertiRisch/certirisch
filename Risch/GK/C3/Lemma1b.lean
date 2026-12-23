import Risch.GK.C3.Lemma1
import Risch.GK.C3.TragerC

/-!
# ADR 0065 GK group 3 (over a constant field `K`): C3-S2, Trager's Lemma [1] (p. 45), `E` is squarefree

Ported from `Risch/GC/C3/Lemma1.lean` (`rad_mul_deriv_mem`, `squarefree_derivC_E`; ADR 0065 §28.49–§28.52, route R),
over `K` with `ClassCBase K` and `PresComplete K` (for C3-S3 through the generic `fibreC2`); same proofs with the
generic twins. The ℚ file is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding val_le_one_of_mem val_ιA_le_one rad_mul_deriv_mem squarefree_derivC_E exists_under val_deriv_core
  val_ιA_one val_ιA_pi ιA_eq bE_mem_OC


variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.AlgCK.ClassCBase K] [Risch.AlgCK.PresComplete K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial Risch.GC.K CompPoly Risch.GK.GCInt Risch.GK.M4.P3 IsDedekindDomain UniqueFactorizationMonoid
open Risch.GC
open Risch.AlgC.M4.P3 hiding card_normalizedFactors_le colRepl colReplV cramer_row dvd_pow_of_primes fyMat fy_mulVec fy_mul_qP fy_mul_ymon hermLoop hermStep length_yreduce lget_map_mul lget_qP lget_solveModV lget_stepS lget_ymon mget_fyMat ne_of_tp normXgcd_inv normXgcd_one qP radP resP resP_ne solveModV solve_correct stepS sysMat toMat_colRepl toMat_colReplV toMat_sysMat toPoly_radP tp_ne trMat trMat_mulVec ymon yval_ymon
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3lb (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable {C : Curve K} [hC : Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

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
          WithZero.exp (-((P.asIdeal.ramificationIdx K[X] : ℕ) : ℤ)) := by
        rw [hD₁, map_mul, map_mul, val_ιA_pi P hπi.ne_zero, val_ιA_one P hD₁π, mul_one]
      have hder := (val_deriv_core hn hl P (bE C B i) hb0).1
      have hb1 := val_le_one_of_mem P hbO
      rw [hvD]
      calc WithZero.exp (-((P.asIdeal.ramificationIdx K[X] : ℕ) : ℤ)) *
            HeightOneSpectrum.valuation (FF C) P (bE C B i)′
          ≤ WithZero.exp (-((P.asIdeal.ramificationIdx K[X] : ℕ) : ℤ)) *
            (HeightOneSpectrum.valuation (FF C) P (bE C B i) *
              WithZero.exp ((P.asIdeal.ramificationIdx K[X] : ℕ) : ℤ)) := mul_le_mul_right hder _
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
  have hsum : ∑ l : Fin C.n, (algebraMap K[X] (RatFunc K) (E * tp (lget u l) - D * tp (mget (derivC C B).M j l))) •
      bE C B l = 0 := by
    have h1 : ιA E * (ιA D * (bE C B j)′) = ιA D * (ιA E * (bE C B j)′) := by ring
    rw [← hu, hM] at h1
    simp only [Risch.GC.K.vecL, Risch.GC.K.bv, Finset.mul_sum] at h1
    rw [← Fin.sum_univ_eq_sum_range (fun l => ιA D * (ιA (tp (mget (derivC C B).M j l)) * bE C B l))] at h1
    simp only [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, map_sub, map_mul, sub_mul,
      Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    convert h1 using 1 <;> refine Finset.sum_congr rfl fun l _ => ?_
    · simp only [Algebra.smul_def, mul_assoc]
    · ring
  have hl := (Fintype.linearIndependent_iff.1 (Risch.GC.K.bE_indep_of C hmax)) _ hsum ⟨k, hk⟩
  rw [map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K)), sub_eq_zero] at hl
  have hMc : tp (mget (derivC C B).M j k) * tp (coord C B j k).2 = tp (coord C B j k).1 * E := by
    rw [mget_derivC hj hk, Risch.Poly.toPoly_div', CPolynomial.toPoly_mul, mul_comm]
    exact EuclideanDomain.mul_div_cancel' hc2 (dvd_mul_of_dvd_right (hEd j hj k hk) _)
  have h2 : tp (lget u k) * tp (coord C B j k).2 = D * tp (coord C B j k).1 := by
    apply mul_left_cancel₀ hE0
    calc E * (tp (lget u k) * tp (coord C B j k).2) = D * tp (mget (derivC C B).M j k) * tp (coord C B j k).2 := by
          rw [← mul_assoc, hl]
      _ = E * (D * tp (coord C B j k).1) := by rw [mul_assoc, hMc]; ring
  exact hcop.symm.dvd_of_dvd_mul_right ⟨tp (lget u k), by rw [← h2]; ring⟩

end Risch.GK.C3
