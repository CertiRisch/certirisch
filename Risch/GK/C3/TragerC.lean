import Risch.GK.C3.Trager
import Risch.GK.C3.ValDeriv
import Risch.GK.M4.P3.H3Q

/-!
# ADR 0065 GK group 3 (over a constant field `K`): C3-S4/S5, system (11) on C1's basis (Trager pp. 46–48)

Ported from `Risch/GC/C3/Trager.lean` (`dvd_of_trager_C`, `det_coprime_C`; ADR 0065 §28.49–§28.52, route R), over `K`
with `ClassCBase K` and `PresComplete K` (for C3-S3 `val_deriv_core`, through the generic `fibreC2`); same proofs with
the generic twins (`Risch.GK.C3`, `Risch.GK.M4.P3.trMat`). The ℚ file is unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C3

open Risch.GC.C3 hiding bE_mem_OC dvd_of_div_mem intValuation_of_mem mem_iff_dvd phiB phiB_mem_OC trager_identity
  val_ιA_one val_ιA_pi ιA_eq exists_under val_deriv_core dvd_of_trager_C det_coprime_C

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [Risch.AlgCK.ClassCBase K] [Risch.AlgCK.PresComplete K]
open scoped Differential Risch
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

open Polynomial Risch.GC.K CompPoly IsDedekindDomain
open Risch.GC hiding algebraMap_injective bE hk
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {C : Curve K} [hC : Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- GI-D6's local instance (ADR 0032). -/
local instance instFactMonicC3tc (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

section S4

variable {B : OrderBasis K} {mc : MaxCert K}

/-- **C3-S4 (Trager, pp. 46–47).** System (11)'s homogeneous form has only the trivial solution modulo `V`, on C1's
basis. -/
theorem dvd_of_trager_C (hB : checkMax C B mc = true) (Bv : Fin C.n → K[X]) (U V T E : K[X]) (hV0 : V ≠ 0)
    (hVsq : IsCoprime V (derivative V)) (hUV : IsCoprime U V) (hTE : T * E = U * V)
    (M : Fin C.n → Fin C.n → K[X])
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
  set e := P.asIdeal.ramificationIdx K[X]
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
theorem det_coprime_C (hB : checkMax C B mc = true) (U V T E : K[X]) (hV0 : V ≠ 0)
    (hVsq : IsCoprime V (derivative V)) (hUV : IsCoprime U V) (hTE : T * E = U * V)
    (M : Fin C.n → Fin C.n → K[X])
    (hM : ∀ i : Fin C.n, ιA E * (bE C B i)′ = ∑ k : Fin C.n, ιA (M i k) * bE C B k)
    (k : ℕ) (hk : 1 ≤ k) : IsCoprime (Risch.GK.M4.P3.trMat U V T M k).det V := by
  classical
  refine isCoprime_of_irreducible_dvd (fun h => hV0 h.2) fun π hπ hπd hπV => ?_
  have : Fact (Irreducible π) := ⟨hπ⟩
  set N := Risch.GK.M4.P3.trMat U V T M k
  have hdet : (N.map (AdjoinRoot.mk π)).det = 0 := by
    rw [show N.map (AdjoinRoot.mk π) = (AdjoinRoot.mk π).mapMatrix N from rfl, ← RingHom.map_det,
      AdjoinRoot.mk_eq_zero]; exact hπd
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  let Bv : Fin C.n → K[X] := fun i =>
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
    rw [Risch.GK.M4.P3.trMat_mulVec] at hr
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

end Risch.GK.C3
