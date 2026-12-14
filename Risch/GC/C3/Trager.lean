import Risch.GC.C3.Val

/-!
# ADR 0065 C3: system (11) is uniquely solvable modulo `V` on C1's basis (Trager pp. 46–48)

* `intValuation_of_mem`: `r ∈ Pᵐ \ Pᵐ⁺¹` gives `v_P(r) = exp(−m)`;
* `val_ιA_pi`, `val_ιA_one`: at a prime over `(π)`, `v_P(π) = exp(−e_P)`, and `v_P(q) = 1` for `π ∤ q`;
* `trager_identity`: `U·V^{k+1}·(φ/V^k)′ = Σⱼ zCoordⱼ·bⱼ` for `φ = Σ Bᵢ bᵢ` (with `E·bᵢ′ = Σ Mᵢⱼ bⱼ`, `TE = UV`);
* **`dvd_of_trager_C`** (C3-S4).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C3

open Polynomial Risch.GC CompPoly IsDedekindDomain
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {C : Curve} [hC : Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3t (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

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

lemma ιA_eq (q : ℚ[X]) : ιA q = algebraMap (Risch.GC.K.OC C) (FF C) (algebraMap ℚ[X] (Risch.GC.K.OC C) q) := rfl

section Over

variable (P : HeightOneSpectrum (Risch.GC.K.OC C)) {π : ℚ[X]} [hLO : P.asIdeal.LiesOver (Ideal.span {π})]
include hLO

/-- At `P` over `(π)`: `q ∈ P ↔ π ∣ q`. -/
lemma mem_iff_dvd (q : ℚ[X]) : algebraMap ℚ[X] (Risch.GC.K.OC C) q ∈ P.asIdeal ↔ π ∣ q := by
  have h : Ideal.span {π} = Ideal.comap (algebraMap ℚ[X] (Risch.GC.K.OC C)) P.asIdeal :=
    (Ideal.over_def P.asIdeal (Ideal.span {π})).trans (Ideal.under_def ℚ[X] P.asIdeal)
  have h2 : algebraMap ℚ[X] (Risch.GC.K.OC C) q ∈ P.asIdeal ↔ q ∈ Ideal.comap (algebraMap ℚ[X] (Risch.GC.K.OC C)) P.asIdeal := Iff.rfl
  rw [h2, ← h, Ideal.mem_span_singleton]

/-- `v_P(q) = 1` when `π ∤ q`. -/
lemma val_ιA_one {q : ℚ[X]} (hq : ¬ π ∣ q) : HeightOneSpectrum.valuation (FF C) P (ιA q) = 1 := by
  rw [ιA_eq, HeightOneSpectrum.valuation_of_algebraMap]
  refine le_antisymm (P.intValuation_le_one _) (not_lt.1 fun h => hq ?_)
  exact (mem_iff_dvd P q).1 ((P.intValuation_lt_one_iff_mem _).1 h)

/-- `v_P(π) = exp(−e_P)`. -/
lemma val_ιA_pi (hπ : π ≠ 0) :
    HeightOneSpectrum.valuation (FF C) P (ιA π) =
      WithZero.exp (-((P.asIdeal.ramificationIdx ℚ[X] : ℕ) : ℤ)) := by
  classical
  set I := (Ideal.span {π}).map (algebraMap ℚ[X] (Risch.GC.K.OC C))
  have hI : I = Ideal.span {algebraMap ℚ[X] (Risch.GC.K.OC C) π} := by
    simp only [I, Ideal.map_span, Set.image_singleton]
  have hr0 : algebraMap ℚ[X] (Risch.GC.K.OC C) π ≠ 0 := fun h => hπ (by
    have := (FaithfulSMul.algebraMap_injective ℚ[X] (Risch.GC.K.OC C)) (h.trans (map_zero _).symm); exact this)
  have hI0 : I ≠ ⊥ := by rw [hI, Ne, Ideal.span_singleton_eq_bot]; exact hr0
  have he := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {π}) P.asIdeal hI0
  have hfin : FiniteMultiplicity P.asIdeal I :=
    FiniteMultiplicity.of_not_isUnit (fun h => P.isPrime.ne_top (Ideal.isUnit_iff.1 h)) hI0
  have h1 : algebraMap ℚ[X] (Risch.GC.K.OC C) π ∈ P.asIdeal ^ (P.asIdeal.ramificationIdx ℚ[X]) := by
    have : P.asIdeal ^ (P.asIdeal.ramificationIdx ℚ[X]) ∣ I := by rw [he]; exact pow_multiplicity_dvd _ _
    have := Ideal.dvd_iff_le.1 this
    rw [hI, Ideal.span_singleton_le_iff_mem] at this; exact this
  have h2 : algebraMap ℚ[X] (Risch.GC.K.OC C) π ∉ P.asIdeal ^ (P.asIdeal.ramificationIdx ℚ[X] + 1) := by
    intro hm
    have : P.asIdeal ^ (P.asIdeal.ramificationIdx ℚ[X] + 1) ∣ I := by
      rw [Ideal.dvd_iff_le, hI, Ideal.span_singleton_le_iff_mem]; exact hm
    rw [hfin.pow_dvd_iff_le_multiplicity, ← he] at this
    omega
  rw [ιA_eq, HeightOneSpectrum.valuation_of_algebraMap, intValuation_of_mem P hr0 h1 h2]

end Over

section Identity

variable (B : OrderBasis)

/-- `φ = Σ Bᵢ·bᵢ`. -/
noncomputable def phiB (Bv : Fin C.n → ℚ[X]) : FF C := ∑ i : Fin C.n, ιA (Bv i) * bE C B i

/-- **The identity behind (6)–(11)** (Trager p. 47): `U·V^{k+1}·(φ/V^k)′ = Σⱼ zCoordⱼ·bⱼ`. -/
lemma trager_identity (Bv : Fin C.n → ℚ[X]) (U V T E : ℚ[X]) (hV : V ≠ 0) (hTE : T * E = U * V)
    (M : Fin C.n → Fin C.n → ℚ[X])
    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k) (k : ℕ) :
    ιA U * ιA V ^ (k + 1) * (phiB B Bv * (ιA V ^ k)⁻¹)′ =
      ∑ j : Fin C.n, ιA (Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) * bE C B j := by
  have hV0 : ιA V ≠ 0 := fun h => hV ((map_eq_zero_iff _ (algebraMap_injective C)).1 h)
  set w := phiB B Bv * (ιA V ^ k)⁻¹
  have hφ : phiB B Bv = w * ιA V ^ k := by
    simp only [w]; rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hV0), mul_one]
  -- `V·φ′ − k·V′·φ = w′·V^{k+1}`
  have hd : ιA V * (phiB B Bv)′ - (k : FF C) * ιA (derivative V) * phiB B Bv = w′ * ιA V ^ (k + 1) := by
    rw [hφ, Derivation.leibniz, Derivation.leibniz_pow, Risch.GCInt.deriv_ιA]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rcases k with _ | k
    · simp; ring
    · simp only [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  -- `φ′`
  have hφ' : (phiB B Bv)′ = ∑ i : Fin C.n, (ιA (derivative (Bv i)) * bE C B i + ιA (Bv i) * (bE C B i)′) := by
    simp only [phiB, map_sum, Derivation.leibniz, smul_eq_mul, Risch.GCInt.deriv_ιA]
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

variable {B : OrderBasis} {mc : MaxCert}

/-- The basis elements are integral. -/
lemma bE_mem_OC (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (i : Fin C.n) : bE C B i ∈ Risch.GC.K.OC C := by
  have : B.elem C i ∈ B.span C := Submodule.subset_span ⟨i, rfl⟩
  rw [hspan, Risch.GC.K.elem_eq C B i (hmax.order.len i i.2)] at this
  exact this

lemma phiB_mem_OC (hmax : Risch.GC.K.BasisFacts C B mc) (hspan : B.span C = (Risch.GC.K.OC C).toSubmodule)
    (Bv : Fin C.n → ℚ[X]) : phiB B Bv ∈ Risch.GC.K.OC C :=
  Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (bE_mem_OC hmax hspan i)

/-- Coordinates: if `φ/V` is integral then `V` divides every `Bᵢ`. -/
lemma dvd_of_div_mem (hB : checkMax C B mc = true) (Bv : Fin C.n → ℚ[X]) {V : ℚ[X]} (hV : V ≠ 0)
    (h : phiB B Bv * (ιA V)⁻¹ ∈ Risch.GC.K.OC C) : ∀ i, V ∣ Bv i := by
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨u, -, hu⟩ := Risch.GC.K.exists_coords hB _ h
  have hV0 : ιA V ≠ 0 := fun h0 => hV ((map_eq_zero_iff _ (algebraMap_injective C)).1 h0)
  have hsum : ∑ i : Fin C.n, (algebraMap ℚ[X] (RatFunc ℚ) (Bv i - V * tp (lget u i))) • bE C B i = 0 := by
    have h1 : phiB B Bv = ιA V * Risch.GC.K.vecL B C u := by
      rw [hu, mul_comm (ιA V), mul_assoc, inv_mul_cancel₀ hV0, mul_one]
    simp only [Risch.GC.K.vecL, Risch.GC.K.bv, phiB, Finset.mul_sum] at h1
    simp only [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, map_sub, map_mul, sub_mul,
      Finset.sum_sub_distrib]
    rw [h1, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, mul_assoc]; rfl
  have := (Fintype.linearIndependent_iff.1 (Risch.GC.K.bE_indep_of C hmax)) _ hsum
  intro i
  have hi := this i
  rw [map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ)), sub_eq_zero] at hi
  exact ⟨_, hi⟩

/-- **C3-S4 (Trager, pp. 46–47).** System (11)'s homogeneous form has only the trivial solution modulo `V`, on C1's
basis. -/
theorem dvd_of_trager_C (hB : checkMax C B mc = true) (Bv : Fin C.n → ℚ[X]) (U V T E : ℚ[X]) (hV0 : V ≠ 0)
    (hVsq : IsCoprime V (derivative V)) (hUV : IsCoprime U V) (hTE : T * E = U * V)
    (M : Fin C.n → Fin C.n → ℚ[X])
    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)
    (k : ℕ) (hk : 1 ≤ k) (hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C Bv U V T M k j) : ∀ i, V ∣ Bv i := by
  classical
  have hmax : Risch.GC.K.BasisFacts C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hspan := Risch.GC.K.span_eq_integralClosure C B mc hB
  obtain ⟨hl, hn⟩ := hmax.order.valid
  by_contra hne
  set φ := phiB B Bv
  have hφO := phiB_mem_OC hmax hspan Bv
  have hιV : ιA V ≠ 0 := fun h0 => hV0 ((map_eq_zero_iff _ (algebraMap_injective C)).1 h0)
  -- some prime sees `φ/V` with a pole
  obtain ⟨P, hP⟩ : ∃ P : HeightOneSpectrum (Risch.GC.K.OC C),
      1 < HeightOneSpectrum.valuation (FF C) P (φ * (ιA V)⁻¹) := by
    by_contra hall
    push_neg at hall
    obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (FF C) _ hall
    exact hne (dvd_of_div_mem hB Bv hV0 (by rw [← hr]; exact r.2))
  obtain ⟨π, -, hπi, hLO⟩ := exists_under P
  set e := P.asIdeal.ramificationIdx ℚ[X]
  have hφv : HeightOneSpectrum.valuation (FF C) P φ ≤ 1 :=
    HeightOneSpectrum.valuation_le_one (K := FF C) P ⟨φ, hφO⟩
  rw [map_mul, map_inv₀] at hP
  -- `π ∣ V`, once
  have hπV : tp π ∣ V := by
    by_contra h
    rw [val_ιA_one P h, inv_one, mul_one] at hP
    exact absurd hφv (not_le.2 hP)
  obtain ⟨V₁, hV₁⟩ := hπV
  have hπ0 : tp π ≠ 0 := hπi.ne_zero
  have hV₁π : ¬ tp π ∣ V₁ := by
    rintro ⟨V₂, rfl⟩
    have hsq := (show V.Separable from hVsq).squarefree
    rw [hV₁, ← mul_assoc] at hsq
    exact hπi.not_isUnit (hsq.of_mul_left (tp π) dvd_rfl)
  have hvV : HeightOneSpectrum.valuation (FF C) P (ιA V) = WithZero.exp (-(e : ℤ)) := by
    rw [hV₁, map_mul, map_mul, val_ιA_pi P hπ0, val_ιA_one P hV₁π, mul_one]
  -- `v(φ) = exp(a)`
  have hφ0 : φ ≠ 0 := by rintro h; rw [h, map_zero, zero_mul] at hP; exact absurd hP (by simp)
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 ((_root_.map_ne_zero _).2 hφ0 :
    HeightOneSpectrum.valuation (FF C) P φ ≠ 0)
  set A := Multiplicative.toAdd a
  have hva : HeightOneSpectrum.valuation (FF C) P φ = WithZero.exp A := ha.symm
  rw [hva, hvV, ← WithZero.exp_neg, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hP
  -- `w = φ/V^k`
  set w := φ * (ιA V ^ k)⁻¹
  have hw0 : w ≠ 0 := mul_ne_zero hφ0 (inv_ne_zero (pow_ne_zero _ hιV))
  have hvw : HeightOneSpectrum.valuation (FF C) P w = WithZero.exp (A + k * e) := by
    rw [map_mul, map_inv₀, map_pow, hva, hvV, ← WithZero.exp_nsmul, ← WithZero.exp_neg, ← WithZero.exp_add]
    congr 1; simp [nsmul_eq_mul]
  have hw1 : HeightOneSpectrum.valuation (FF C) P w ≠ 1 := by
    rw [hvw, ← WithZero.exp_zero, Ne, WithZero.exp_injective.eq_iff]
    have : (1 : ℤ) * e ≤ k * e := Int.mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    omega
  have hder := (val_deriv_core hn hl P w hw0).2 hw1
  -- the identity, divided by `V`
  have hid := trager_identity B Bv U V T E hV0 hTE M hM k
  choose c hc using hZ
  set G₁ := ∑ j : Fin C.n, ιA (c j) * bE C B j
  have hG : ιA U * ιA V ^ k * w′ = G₁ := by
    apply mul_left_cancel₀ hιV
    rw [show ιA V * (ιA U * ιA V ^ k * w′) = ιA U * ιA V ^ (k + 1) * w′ by ring, hid]
    simp only [G₁, Finset.mul_sum, hc, map_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hGO : G₁ ∈ Risch.GC.K.OC C :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (bE_mem_OC hmax hspan j)
  have hGv : HeightOneSpectrum.valuation (FF C) P G₁ ≤ 1 :=
    HeightOneSpectrum.valuation_le_one (K := FF C) P ⟨G₁, hGO⟩
  have hπU : ¬ tp π ∣ U := fun h => hπi.not_isUnit (hUV.isUnit_of_dvd' h ⟨V₁, hV₁⟩)
  rw [← hG, map_mul, map_mul, map_pow, val_ιA_one P hπU, hvV, hder, hvw, one_mul, ← WithZero.exp_nsmul,
    ← WithZero.exp_add, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp] at hGv
  simp only [nsmul_eq_mul] at hGv
  push_cast at hGv
  nlinarith

open Matrix in
/-- **C3-S5 (Trager, p. 48).** System (11)'s determinant is coprime to `V`, on C1's basis. (P3's `det_coprime`, with
`dvd_of_trager_C` in place of the smooth-model H3.) -/
theorem det_coprime_C (hB : checkMax C B mc = true) (U V T E : ℚ[X]) (hV0 : V ≠ 0)
    (hVsq : IsCoprime V (derivative V)) (hUV : IsCoprime U V) (hTE : T * E = U * V)
    (M : Fin C.n → Fin C.n → ℚ[X])
    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)
    (k : ℕ) (hk : 1 ≤ k) : IsCoprime (Risch.AlgC.M4.P3.trMat U V T M k).det V := by
  classical
  refine isCoprime_of_irreducible_dvd (fun h => hV0 h.2) fun π hπ hπd hπV => ?_
  have : Fact (Irreducible π) := ⟨hπ⟩
  set N := Risch.AlgC.M4.P3.trMat U V T M k
  have hdet : (N.map (AdjoinRoot.mk π)).det = 0 := by
    rw [show N.map (AdjoinRoot.mk π) = (AdjoinRoot.mk π).mapMatrix N from rfl, ← RingHom.map_det,
      AdjoinRoot.mk_eq_zero]; exact hπd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let Bv : Fin C.n → ℚ[X] := fun i =>
    Function.surjInv (AdjoinRoot.mk_surjective : Function.Surjective (AdjoinRoot.mk π)) (w i)
  have hBv : ∀ i, AdjoinRoot.mk π (Bv i) = w i := fun i => Function.surjInv_eq _ _
  obtain ⟨q, hq⟩ := hπV
  have hq0 : q ≠ 0 := by rintro rfl; rw [mul_zero] at hq; exact hV0 hq
  have hNB : ∀ j, π ∣ (N *ᵥ Bv) j := fun j => by
    rw [← AdjoinRoot.mk_eq_zero, RingHom.map_mulVec]
    have : (AdjoinRoot.mk π ∘ Bv) = w := funext hBv
    rw [this, hw]; rfl
  have hZ : ∀ j, V ∣ Risch.AlgC.M4.P3.zCoord C (fun i => q * Bv i) U V T M k j := fun j => by
    obtain ⟨r, hr⟩ := hNB j
    rw [Risch.AlgC.M4.P3.trMat_mulVec] at hr
    refine ⟨U * (derivative q * Bv j + q * derivative (Bv j)) + r, ?_⟩
    simp only [Risch.AlgC.M4.P3.zCoord, derivative_mul]
    have : T * ∑ i, q * Bv i * M i j = q * (T * ∑ i, Bv i * M i j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    linear_combination q * hr - r * hq
  have hdiv := dvd_of_trager_C hB (fun i => q * Bv i) U V T E hV0 hVsq hUV hTE M hM k hk hZ
  apply hw0
  funext i
  rw [← hBv i, Pi.zero_apply, AdjoinRoot.mk_eq_zero]
  have := hdiv i
  rw [hq, mul_comm π q] at this
  exact (mul_dvd_mul_iff_left hq0).1 this

end S4

end Risch.GC.C3
