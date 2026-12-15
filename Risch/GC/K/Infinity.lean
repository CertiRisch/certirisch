import Risch.GC.K.Defs
import Risch.G0.Subst

/-!
# General curves: the curve at infinity (ADR 0025 S5; stage G1b)

`σ : ℚ(x) → ℚ(x)`, `x ↦ 1/x` (`Risch.G0.substRF`), is an involution. With `E = infExp`, the
coefficient reversal `recip` gives `ι (recip a k) = xᵏ σ(ι a)` for `deg a ≤ k`, hence

  `f∞ = C(x^{nE}) · (f^σ).comp (C(x^{−E}) · W)`   (`toPolyK_atInf`).

So `f∞` is irreducible with `f` (S5, `irreducible_atInf`), and `AdjoinRoot.lift` in both directions
gives `FF C ≃ FF C.atInf` with `x ↦ 1/t`, `y ↦ w / t^E` (S5, `atInf_equiv`).
-/

open Polynomial CompPoly

set_option linter.unusedSectionVars false

namespace Risch.GC.K

variable {K : Type} [Field K] [DecidableEq K]

local notation "ι" => algebraMap (Polynomial K) (RatFunc K)
local notation "tp" => CPolynomial.toPoly

/-! ## `σ : x ↦ 1/x` (generic over the field, to avoid the `Algebra ℚ` diamond) -/

section Sigma

variable {k : Type} [Field k]

lemma X_inv_not_const : ¬∃ c, (RatFunc.X : RatFunc k)⁻¹ = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h1 : (RatFunc.X : RatFunc k) = RatFunc.C c⁻¹ := by
    rw [map_inv₀, ← hc, inv_inv]
  have := congrArg RatFunc.intDegree h1
  rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
  exact one_ne_zero this

/-- `σ : x ↦ 1/x` on `k(x)`. -/
noncomputable def sigG : RatFunc k →+* RatFunc k := Risch.G0.substRF _ (X_inv_not_const (k := k))

lemma sigG_apply (f : RatFunc k) : sigG f = Risch.G0.substRF _ (X_inv_not_const (k := k)) f := rfl

lemma sigG_X : sigG (RatFunc.X : RatFunc k) = RatFunc.X⁻¹ := Risch.G0.substRF_X _ X_inv_not_const

lemma sigG_alg (p : Polynomial k) :
    sigG (algebraMap (Polynomial k) (RatFunc k) p) = aeval (RatFunc.X : RatFunc k)⁻¹ p :=
  Risch.G0.substRF_algebraMap _ X_inv_not_const p

lemma sigG_sigG (f : RatFunc k) : sigG (sigG f) = f := by
  induction f using RatFunc.induction_on' with
  | _ p q hq =>
    rw [RatFunc.mk_eq_div, sigG_apply, sigG_apply, Risch.G0.substRF_div, map_div₀,
      ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, map_inv₀,
      Risch.G0.substRF_X, inv_inv]
    have ha : ∀ r : Polynomial k, aeval (RatFunc.X : RatFunc k) r =
        algebraMap (Polynomial k) (RatFunc k) r := by
      intro r; rw [← RatFunc.algebraMap_X, aeval_algebraMap_apply, aeval_X_left_apply]
    rw [ha, ha]

/-- Coefficient reversal: `Σ_{j ≤ m} p_{m−j} xʲ = xᵐ σ(p)` for `deg p ≤ m`. -/
lemma sigG_rev (p : Polynomial k) (m : ℕ) (hm : p.natDegree ≤ m) :
    algebraMap (Polynomial k) (RatFunc k)
        (∑ j ∈ Finset.range (m + 1), Polynomial.C (p.coeff (m - j)) * X ^ j) =
      (RatFunc.X : RatFunc k) ^ m * sigG (algebraMap (Polynomial k) (RatFunc k) p) := by
  have hX : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  rw [sigG_alg, aeval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.mul_sum, map_sum,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega, map_mul, map_pow,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C, Algebra.smul_def, RatFunc.algebraMap_eq_C,
    inv_pow, ← mul_assoc, mul_comm ((RatFunc.X : RatFunc k) ^ m), mul_assoc]
  congr 1
  rw [show m = (m - j) + j by omega, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hX), mul_one,
    show m - j + j - j = m - j by omega]

end Sigma

/-- `σ` on `ℚ(x)`. -/
noncomputable abbrev sigK : RatFunc K →+* RatFunc K := sigG

lemma sigK_X : sigK (RatFunc.X : RatFunc K) = RatFunc.X⁻¹ := sigG_X

lemma sigK_sigK (f : RatFunc K) : sigK (sigK f) = f := sigG_sigG f

lemma sigK_comp_sigK : (sigK (K := K)).comp sigK = RingHom.id _ := RingHom.ext sigK_sigK

/-- `σ` fixes the constants (ADR 0057 amendment C). -/
lemma sigK_const (a : K) : sigK (algebraMap K (RatFunc K) a) = algebraMap K (RatFunc K) a := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, sigK, sigG_alg, Polynomial.aeval_C,
    RatFunc.algebraMap_eq_C, RatFunc.algebraMap_C]

/-- `σ` as a ring automorphism. -/
noncomputable def sigE : RatFunc K ≃+* RatFunc K :=
  RingEquiv.ofRingHom sigK sigK sigK_comp_sigK sigK_comp_sigK

lemma sigE_coe : ((sigE (K := K)) : RatFunc K →+* RatFunc K) = sigK := rfl

/-! ## Coefficient reversal -/

lemma toPoly_recip (a : (Poly K)) (k : ℕ) :
    tp (recip a k) = ∑ j ∈ Finset.range (k + 1), Polynomial.C ((tp a).coeff (k - j)) * X ^ j := by
  rw [recip, toPoly_list_sum, List.map_map, list_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pCK, pXK,
    CPolynomial.C_toPoly, CPolynomial.X_toPoly, CPolynomial.toPoly_coeff]

/-- `recip a k = tᵏ a(1/t)` for `deg a ≤ k`. -/
lemma ι_recip (a : (Poly K)) (k : ℕ) (hk : (tp a).natDegree ≤ k) :
    ι (tp (recip a k)) = (RatFunc.X : RatFunc K) ^ k * sigK (ι (tp a)) := by
  rw [toPoly_recip]; exact sigG_rev _ k hk

/-! ## The exponent `E` -/

lemma ceil_le {d m : ℕ} (hm : 0 < m) : d ≤ m * ((d + m - 1) / m) := by
  have h1 := Nat.div_add_mod (d + m - 1) m
  have h2 := Nat.mod_lt (d + m - 1) hm
  generalize m * ((d + m - 1) / m) = M at *
  omega

lemma le_foldl_infExp (g : ℕ → ℕ) (b : ℕ → Bool) :
    ∀ (l : List ℕ) (acc : ℕ), acc ≤ l.foldl (fun acc i => if b i then acc else max acc (g i)) acc ∧
      ∀ i ∈ l, b i = false → g i ≤ l.foldl (fun acc i => if b i then acc else max acc (g i)) acc
  | [], acc => ⟨le_rfl, by simp⟩
  | i :: l, acc => by
    obtain ⟨h1, h2⟩ := le_foldl_infExp g b l (if b i then acc else max acc (g i))
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨le_trans (by split_ifs <;> simp) h1, ?_⟩
    rintro j (rfl | hj) hb
    · exact le_trans (by simp [hb]) h1
    · exact h2 j hj hb

lemma natDegree_le_infExp (C : Curve K) (i : ℕ) (hi : i < C.n) :
    (tp (C.low.getD i 0)).natDegree ≤ (C.n - i) * C.infExp := by
  by_cases ha : C.low.getD i 0 = 0
  · rw [ha, CPolynomial.toPoly_zero, natDegree_zero]; exact Nat.zero_le _
  · have hb := (le_foldl_infExp (fun i => ((C.low.getD i 0).natDegree + (C.n - i) - 1) / (C.n - i))
      (fun i => C.low.getD i 0 == 0) (List.range C.n) 0).2 i (List.mem_range.2 hi)
      (by simpa using ha)
    have hE : ((C.low.getD i 0).natDegree + (C.n - i) - 1) / (C.n - i) ≤ C.infExp := by
      simpa [Curve.infExp] using hb
    rw [CPolynomial.toPoly_natDegree]
    exact le_trans (ceil_le (by omega)) (Nat.mul_le_mul_left _ hE)

/-! ## `f∞` from `f` -/

lemma toPolyK_eq (C : Curve K) : C.toPolyK = X ^ C.n + ∑ i ∈ Finset.range C.n,
    Polynomial.C (ι (tp (C.low.getD i 0))) * X ^ i := by
  simp [Curve.toPolyK, Curve.toPoly, Polynomial.map_add, Polynomial.map_sum]

lemma atInf_low (C : Curve K) (i : ℕ) (hi : i < C.n) :
    C.atInf.low.getD i 0 = recip (C.low.getD i 0) ((C.n - i) * C.infExp) := by
  simp [Curve.atInf, hi]

/-- `f∞ = C(x^{nE}) · (f^σ).comp (C(x^{−E}) · W)`. -/
lemma toPolyK_atInf (C : Curve K) :
    C.atInf.toPolyK = Polynomial.C ((RatFunc.X : RatFunc K) ^ (C.n * C.infExp)) *
      (C.toPolyK.map (sigK : RatFunc K →+* RatFunc K)).comp
        (Polynomial.C ((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹ * X) := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  set E := C.infExp
  rw [toPolyK_eq, toPolyK_eq, show C.atInf.n = C.n from rfl]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, add_comp, pow_comp, X_comp, sum_comp, mul_comp, C_comp,
    mul_add, Finset.mul_sum]
  congr 1
  · rw [mul_pow, ← mul_assoc, ← C_pow, ← C_mul, inv_pow, ← pow_mul, mul_comm E C.n,
      mul_inv_cancel₀ (pow_ne_zero _ hX), C_1, one_mul]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [atInf_low C i hi', ι_recip _ _ (natDegree_le_infExp C i hi'), mul_pow, ← C_pow, ← mul_assoc,
      ← mul_assoc, ← C_mul, ← C_mul]
    congr 2
    rw [show C.n * E = (C.n - i) * E + i * E by rw [← add_mul]; congr 1; omega, pow_add, inv_pow,
      ← pow_mul, mul_comm E i]
    field_simp
    ring

/-! ## S5 -/

section S5

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- **S5 (G1).** The curve at infinity is irreducible, and its function field is that of `C`, with
`x ↦ 1/t` and `y ↦ w / t^E`. -/
theorem irreducible_atInf : Irreducible C.atInf.toPolyK := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  rw [toPolyK_atInf, irreducible_isUnit_mul (isUnit_C.2 (pow_ne_zero _ hX).isUnit)]
  set v := ((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹
  let _ : Invertible v := invertibleOfNonzero (inv_ne_zero (pow_ne_zero _ hX))
  have h1 : Irreducible (C.toPolyK.map sigK) := by
    have := (MulEquiv.irreducible_iff (mapEquiv sigE)).2 (Fact.out : Irreducible C.toPolyK)
    rwa [mapEquiv_apply, sigE_coe] at this
  have h2 := (MulEquiv.irreducible_iff (algEquivCMulXAddC v 0)).2 h1
  rwa [algEquivCMulXAddC_apply, map_zero, add_zero, ← comp_eq_aeval] at h2

/-- `atInf_equiv` over any field (ADR 0065 D-C5-2). -/
theorem atInf_equiv_any [Fact (Irreducible C.atInf.toPolyK)] :
    ∃ φ : FF C ≃+* FF C.atInf, φ (xF C) = (xF C.atInf)⁻¹ ∧
      φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      ∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a := by
  have hX : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have hxC : xF C = AdjoinRoot.of C.toPolyK RatFunc.X := by rw [xF, AdjoinRoot.algebraMap_eq]
  have hxI : xF C.atInf = AdjoinRoot.of C.atInf.toPolyK RatFunc.X := by
    rw [xF, AdjoinRoot.algebraMap_eq]
  have hx0 : xF C ≠ 0 := by rw [hxC]; exact (_root_.map_ne_zero _).2 hX
  have hsig : sigK ((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹ = RatFunc.X ^ C.infExp := by
    rw [map_inv₀, map_pow, sigK_X, inv_pow, inv_inv]
  -- φ : y ↦ w · t^{−E}
  have hφ : eval₂ ((AdjoinRoot.of C.atInf.toPolyK).comp sigK)
      (yF C.atInf * (xF C.atInf ^ C.infExp)⁻¹) C.toPolyK = 0 := by
    have h0 := (congrArg (eval₂ (AdjoinRoot.of C.atInf.toPolyK) (yF C.atInf))
      (toPolyK_atInf C)).symm.trans (AdjoinRoot.eval₂_root _)
    rw [eval₂_mul, eval₂_C, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, eval₂_map] at h0
    have hne : AdjoinRoot.of C.atInf.toPolyK ((RatFunc.X : RatFunc K) ^ (C.n * C.infExp)) ≠ 0 :=
      (_root_.map_ne_zero _).2 (pow_ne_zero _ hX)
    have := (mul_eq_zero.1 h0).resolve_left hne
    rwa [map_inv₀, map_pow, ← hxI, mul_comm] at this
  -- ψ : w ↦ y · x^{−E}
  have hψ : eval₂ ((AdjoinRoot.of C.toPolyK).comp sigK)
      (yF C * (xF C ^ C.infExp)⁻¹) C.atInf.toPolyK = 0 := by
    rw [toPolyK_atInf, eval₂_mul, eval₂_C, eval₂_comp, eval₂_mul, eval₂_C, eval₂_X, eval₂_map,
      RingHom.comp_assoc, sigK_comp_sigK, RingHom.comp_id]
    have : ((AdjoinRoot.of C.toPolyK).comp sigK) ((RatFunc.X : RatFunc K) ^ C.infExp)⁻¹ *
        (yF C * (xF C ^ C.infExp)⁻¹) = yF C := by
      rw [RingHom.comp_apply, hsig, map_pow, ← hxC, mul_comm (yF C), ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hx0), one_mul]
    rw [this, yF, AdjoinRoot.eval₂_root, mul_zero]
  set φ := AdjoinRoot.lift _ _ hφ
  set ψ := AdjoinRoot.lift _ _ hψ
  have hφof : ∀ r, φ (AdjoinRoot.of C.toPolyK r) = AdjoinRoot.of C.atInf.toPolyK (sigK r) :=
    fun r => AdjoinRoot.lift_of hφ
  have hψof : ∀ r, ψ (AdjoinRoot.of C.atInf.toPolyK r) = AdjoinRoot.of C.toPolyK (sigK r) :=
    fun r => AdjoinRoot.lift_of hψ
  have hφx : φ (xF C) = (xF C.atInf)⁻¹ := by rw [hxC, hφof, sigK_X, map_inv₀, ← hxI]
  have hψx : ψ (xF C.atInf) = (xF C)⁻¹ := by rw [hxI, hψof, sigK_X, map_inv₀, ← hxC]
  have hφy : φ (yF C) = yF C.atInf * (xF C.atInf ^ C.infExp)⁻¹ := AdjoinRoot.lift_root hφ
  have hψy : ψ (yF C.atInf) = yF C * (xF C ^ C.infExp)⁻¹ := AdjoinRoot.lift_root hψ
  have hψφ : ψ.comp φ = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun r => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, hφof, hψof, sigK_sigK, RingHom.comp_apply,
        RingHom.id_apply]
    · rw [RingHom.comp_apply, RingHom.id_apply]
      change ψ (φ (yF C)) = yF C
      rw [hφy, map_mul, map_inv₀, map_pow, hψy, hψx, inv_pow, inv_inv,
        inv_mul_cancel_right₀ (pow_ne_zero _ hx0)]
  have hφψ : φ.comp ψ = RingHom.id _ := by
    have hxI0 : xF C.atInf ≠ 0 := by rw [hxI]; exact (_root_.map_ne_zero _).2 hX
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun r => ?_) ?_
    · rw [RingHom.comp_apply, RingHom.comp_apply, hψof, hφof, sigK_sigK, RingHom.comp_apply,
        RingHom.id_apply]
    · rw [RingHom.comp_apply, RingHom.id_apply]
      change φ (ψ (yF C.atInf)) = yF C.atInf
      rw [hψy, map_mul, map_inv₀, map_pow, hφy, hφx, inv_pow, inv_inv,
        inv_mul_cancel_right₀ (pow_ne_zero _ hxI0)]
  have hφK : ∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a := fun a => by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), AdjoinRoot.algebraMap_eq, hφof,
      sigK_const, IsScalarTower.algebraMap_apply K (RatFunc K) (FF C.atInf), AdjoinRoot.algebraMap_eq]
  exact ⟨RingEquiv.ofRingHom φ ψ hφψ hψφ, hφx, hφy, hφK⟩

end S5

/-- **S5 (ADR 0057 amendment C; pinned with `[CharZero K]`)**, the corollary of `atInf_equiv_any`. -/
theorem atInf_equiv [CharZero K] (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)] :
    ∃ φ : FF C ≃+* FF C.atInf, φ (xF C) = (xF C.atInf)⁻¹ ∧
      φ (yF C) = yF C.atInf * ((xF C.atInf) ^ C.infExp)⁻¹ ∧
      ∀ a : K, φ (algebraMap K (FF C) a) = algebraMap K (FF C.atInf) a :=
  atInf_equiv_any C

end Risch.GC.K
