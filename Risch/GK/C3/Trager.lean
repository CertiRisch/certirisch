import Risch.GK.C3.Val

/-!
# ADR 0065 GK group 3 (over a field `K`): ADR 0065 C3: system (11) is uniquely solvable modulo `V` on C1's basis (Trager pp. 46–48)

Ported from `Risch/GC/C3/Trager.lean` (ADR 0065 §28.49, route R): only the declarations in the closure of class C's
class C's old ℚ run (`integrateMCc`, removed in ADR 0065 §28.59) and its completeness proof that are specific to `ℚ`, with a constant field `K` for `ℚ`; same bodies
and proofs, the generic twins (`Risch.GC.K`) in place of the ℚ lemmas. The ℚ file is unchanged. Its original
description follows.

* `intValuation_of_mem`: `r ∈ Pᵐ \ Pᵐ⁺¹` gives `v_P(r) = exp(−m)`;
* `val_ιA_pi`, `val_ιA_one`: at a prime over `(π)`, `v_P(π) = exp(−e_P)`, and `v_P(q) = 1` for `π ∤ q`;
* `trager_identity`: `U·V^{k+1}·(φ/V^k)′ = Σⱼ zCoordⱼ·bⱼ` for `φ = Σ Bᵢ bᵢ` (with `E·bᵢ′ = Σ Mᵢⱼ bⱼ`, `TE = UV`);
* **`dvd_of_trager_C`** (C3-S4).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding bE_mem_OC dvd_of_div_mem intValuation_of_mem mem_iff_dvd phiB phiB_mem_OC trager_identity val_ιA_one val_ιA_pi ιA_eq


variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial Risch.GC.K CompPoly IsDedekindDomain
open Risch.GC hiding algebraMap_injective bE hk
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {C : Curve K} [hC : Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3t (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- `r ∈ Pᵐ`, `r ∉ Pᵐ⁺¹` give `v_P(r) = exp(−m)`. -/
lemma intValuation_of_mem (P : HeightOneSpectrum (Risch.GC.K.OC C)) {r : (Risch.GC.K.OC C)} (hr : r ≠ 0) {m : ℕ}
    (h1 : r ∈ P.asIdeal ^ m) (h2 : r ∉ P.asIdeal ^ (m + 1)) : P.intValuation r = WithZero.exp (-(m : ℤ)) := by
  obtain ⟨k, hk⟩ := WithZero.ne_zero_iff_exists.1 (P.intValuation_ne_zero r hr)
  rw [← P.intValuation_le_pow_iff_mem, ← hk] at h1 h2
  change WithZero.exp (Multiplicative.toAdd k) ≤ _ at h1
  change ¬ WithZero.exp (Multiplicative.toAdd k) ≤ _ at h2
  rw [WithZero.exp_le_exp] at h1 h2
  rw [← hk]
  change WithZero.exp (Multiplicative.toAdd k) = _
  congr 1
  push_cast at h2
  omega

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma ιA_eq (q : K[X]) : ιA q = algebraMap (Risch.GC.K.OC C) (FF C) (algebraMap K[X] (Risch.GC.K.OC C) q) := rfl

section Over

variable (P : HeightOneSpectrum (Risch.GC.K.OC C)) {π : K[X]} [hLO : P.asIdeal.LiesOver (Ideal.span {π})]
include hLO

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- At `P` over `(π)`: `q ∈ P ↔ π ∣ q`. -/
lemma mem_iff_dvd (q : K[X]) : algebraMap K[X] (Risch.GC.K.OC C) q ∈ P.asIdeal ↔ π ∣ q := by
  have h : Ideal.span {π} = Ideal.comap (algebraMap K[X] (Risch.GC.K.OC C)) P.asIdeal :=
    (Ideal.over_def P.asIdeal (Ideal.span {π})).trans (Ideal.under_def K[X] P.asIdeal)
  have h2 : algebraMap K[X] (Risch.GC.K.OC C) q ∈ P.asIdeal ↔ q ∈ Ideal.comap (algebraMap K[X] (Risch.GC.K.OC C)) P.asIdeal := Iff.rfl
  rw [h2, ← h, Ideal.mem_span_singleton]

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- `v_P(q) = 1` when `π ∤ q`. -/
lemma val_ιA_one {q : K[X]} (hq : ¬ π ∣ q) : HeightOneSpectrum.valuation (FF C) P (ιA q) = 1 := by
  rw [ιA_eq, HeightOneSpectrum.valuation_of_algebraMap]
  refine le_antisymm (P.intValuation_le_one _) (not_lt.1 fun h => hq ?_)
  exact (mem_iff_dvd P q).1 ((P.intValuation_lt_one_iff_mem _).1 h)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- `v_P(π) = exp(−e_P)`. -/
lemma val_ιA_pi (hπ : π ≠ 0) :
    HeightOneSpectrum.valuation (FF C) P (ιA π) =
      WithZero.exp (-((P.asIdeal.ramificationIdx K[X] : ℕ) : ℤ)) := by
  classical
  set I := (Ideal.span {π}).map (algebraMap K[X] (Risch.GC.K.OC C))
  have hI : I = Ideal.span {algebraMap K[X] (Risch.GC.K.OC C) π} := by
    simp only [I, Ideal.map_span, Set.image_singleton]
  have hr0 : algebraMap K[X] (Risch.GC.K.OC C) π ≠ 0 := fun h => hπ (by
    have := (FaithfulSMul.algebraMap_injective K[X] (Risch.GC.K.OC C)) (h.trans (map_zero _).symm); exact this)
  have hI0 : I ≠ ⊥ := by rw [hI, Ne, Ideal.span_singleton_eq_bot]; exact hr0
  have he := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {π}) P.asIdeal hI0
  have hfin : FiniteMultiplicity P.asIdeal I :=
    FiniteMultiplicity.of_not_isUnit (fun h => P.isPrime.ne_top (Ideal.isUnit_iff.1 h)) hI0
  have h1 : algebraMap K[X] (Risch.GC.K.OC C) π ∈ P.asIdeal ^ (P.asIdeal.ramificationIdx K[X]) := by
    have : P.asIdeal ^ (P.asIdeal.ramificationIdx K[X]) ∣ I := by rw [he]; exact pow_multiplicity_dvd _ _
    have := Ideal.dvd_iff_le.1 this
    rw [hI, Ideal.span_singleton_le_iff_mem] at this; exact this
  have h2 : algebraMap K[X] (Risch.GC.K.OC C) π ∉ P.asIdeal ^ (P.asIdeal.ramificationIdx K[X] + 1) := by
    intro hm
    have : P.asIdeal ^ (P.asIdeal.ramificationIdx K[X] + 1) ∣ I := by
      rw [Ideal.dvd_iff_le, hI, Ideal.span_singleton_le_iff_mem]; exact hm
    rw [hfin.pow_dvd_iff_le_multiplicity, ← he] at this
    omega
  rw [ιA_eq, HeightOneSpectrum.valuation_of_algebraMap, intValuation_of_mem P hr0 h1 h2]

end Over

section Identity

variable (B : OrderBasis K)

/-- `φ = Σ Bᵢ·bᵢ`. -/
noncomputable def phiB (Bv : Fin C.n → K[X]) : FF C := ∑ i : Fin C.n, ιA (Bv i) * bE C B i

/-- **The identity behind (6)–(11)** (Trager p. 47): `U·V^{k+1}·(φ/V^k)′ = Σⱼ zCoordⱼ·bⱼ`. -/
lemma trager_identity (Bv : Fin C.n → K[X]) (U V T E : K[X]) (hV : V ≠ 0) (hTE : T * E = U * V)
    (M : Fin C.n → Fin C.n → K[X])
    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k) (k : ℕ) :
    ιA U * ιA V ^ (k + 1) * (phiB B Bv * (ιA V ^ k)⁻¹)′ =
      ∑ j : Fin C.n, ιA (Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) * bE C B j := by
  have hV0 : ιA V ≠ 0 := fun h => hV ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
  set w := phiB B Bv * (ιA V ^ k)⁻¹
  have hφ : phiB B Bv = w * ιA V ^ k := by
    simp only [w]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hV0), mul_one]
  -- `V·φ′ − k·V′·φ = w′·V^{k+1}`
  have hd : ιA V * (phiB B Bv)′ - (k : FF C) * ιA (derivative V) * phiB B Bv = w′ * ιA V ^ (k + 1) := by
    rw [hφ, Derivation.leibniz, Derivation.leibniz_pow, Risch.GK.GCInt.deriv_ιA]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rcases k with _ | k
    · simp; ring
    · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  -- `φ′`
  have hφ' : (phiB B Bv)′ = ∑ i : Fin C.n, (ιA (derivative (Bv i)) * bE C B i + ιA (Bv i) * (bE C B i)′) := by
    simp only [phiB, map_sum, Derivation.leibniz, smul_eq_mul, Risch.GK.GCInt.deriv_ιA]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- `U·V·bᵢ′ = T·Σⱼ Mᵢⱼ bⱼ`
  have hUV : ∀ i : Fin C.n, ιA U * ιA V * (bE C B i)′ = ιA T * ∑ j : Fin C.n, ιA (M i j) * bE C B j := by
    intro i; rw [← hM i, ← mul_assoc, ← map_mul, ← map_mul, hTE]
  have hrhs : ∑ j : Fin C.n, ιA (Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) * bE C B j =
      ∑ j : Fin C.n, (ιA U * ιA V * ιA (derivative (Bv j)) - (k : FF C) * ιA U * ιA (derivative V) * ιA (Bv j)) *
        bE C B j + ∑ i : Fin C.n, ιA (Bv i) * (ιA T * ∑ j : Fin C.n, ιA (M i j) * bE C B j) := by
    simp only [Risch.AlgC.M4.P3.zCoord, map_add, map_sub, map_mul, map_natCast, map_sum, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs, show ιA U * ιA V ^ (k + 1) * w′ = ιA U * (w′ * ιA V ^ (k + 1)) by ring, ← hd, hφ']
  simp only [← hUV, phiB, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.sum_add_distrib, mul_sub,
    Finset.sum_sub_distrib]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

end Identity

section S4

variable {B : OrderBasis K} {mc : MaxCert K}

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- The basis elements are integral. -/
lemma bE_mem_OC (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (i : Fin C.n) : bE C B i ∈ Risch.GC.K.OC C := by
  have : B.elem C i ∈ B.span C := Submodule.subset_span ⟨i, rfl⟩
  rw [hspan, Risch.GC.K.elem_eq C B i (hmax.order.len i i.2)] at this
  exact this

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
lemma phiB_mem_OC (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (Bv : Fin C.n → K[X]) : phiB B Bv ∈ Risch.GC.K.OC C :=
  Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (bE_mem_OC hmax hspan i)

omit [Differential K] [Fact (∀ c : K, c′ = 0)] in
/-- Coordinates: if `φ/V` is integral then `V` divides every `Bᵢ`. -/
lemma dvd_of_div_mem (hB : checkMax C B mc = true) (Bv : Fin C.n → K[X]) {V : K[X]} (hV : V ≠ 0)
    (h : phiB B Bv * (ιA V)⁻¹ ∈ Risch.GC.K.OC C) : ∀ i, V ∣ Bv i := by
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨u, -, hu⟩ := Risch.GC.K.exists_coords hB _ h
  have hV0 : ιA V ≠ 0 := fun h0 => hV ((map_eq_zero_iff _ (algebraMap_injective C)).1 h0)
  have hsum : ∑ i : Fin C.n, (algebraMap K[X] (RatFunc K) (Bv i - V * tp (lget u i))) • bE C B i = 0 := by
    have h1 : phiB B Bv = ιA V * Risch.GC.K.vecL B C u := by
      rw [hu, mul_comm (ιA V), mul_assoc, inv_mul_cancel₀ hV0, mul_one]
    simp only [Risch.GC.K.vecL, Risch.GC.K.bv, phiB, Finset.mul_sum] at h1
    simp only [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, map_sub, map_mul, sub_mul,
      Finset.sum_sub_distrib]
    rw [h1, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, mul_assoc]
  have := (Fintype.linearIndependent_iff.1 (Risch.GC.K.bE_indep_of C hmax)) _ hsum
  intro i
  have hi := this i
  rw [map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K)), sub_eq_zero] at hi
  exact ⟨_, hi⟩

end S4

end Risch.GK.C3
