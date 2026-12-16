import Risch.GC.C5c.Riemann
import Risch.GC.R2Accept
import Risch.GC.K.InfLocal
import Risch.G5.NormCount

/-!
# ADR 0065 C5c-2, L1c: the span count `ℓ(m·(x)_∞) ≥ n·m + 1 − g` (§19.7)

Part 1: C1's `φ` (`AC.phiInf`, an explicit lift) is GC/K's `phiInf` (a classical choice): both send `x ↦ 1/t`,
`y ↦ t^{−E}·w`. So C1's δ relation `Bi_j = t^{δ_j}·φ(B_j)` (`AC.delta_elem`) holds with GC/K's `phiInf`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch.GC Risch.GC.K IsDedekindDomain Polynomial

variable {F : Type} [Field F] [DecidableEq F] [PerfectField F] (C : Curve F) [Fact (Irreducible C.toPolyK)]
  [Algebra.IsSeparable (RatFunc F) (FF C)]

/-- C1's `φ` is GC/K's `phiInf`. -/
lemma phiInf_eq_AC : (K.phiInf C : FF C →+* FF C.atInf) = AC.phiInf C := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · refine RingHom.ext fun r => ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe]
    rw [← AdjoinRoot.algebraMap_eq, K.phiInf_algebraMap, AC.phiInf_of]
  · change K.phiInf C (yF C) = AC.phiInf C (yF C)
    rw [K.phiInf_yF, AC.phiInf_y, AC.tInvE, mul_comm, xF, ← map_pow, ← map_inv₀, AdjoinRoot.algebraMap_eq]

/-! ## The valuation of `t` at a place at infinity -/

local notation "pX" => (Ideal.span {(Polynomial.X : Polynomial F)})

/-- `ord_w t = e_w`: the valuation of `t` at a place at infinity is `exp (−e_w)`. -/
lemma intValuation_t (w : K.InfPlace C) :
    w.1.intValuation (algebraMap (Polynomial F) (K.OC C.atInf) Polynomial.X) = WithZero.exp (-(eInf C w : ℤ)) := by
  have hX := tInf_ne_zero C
  have := liesOver_inf C w
  have hp : (pX : Ideal (Polynomial F)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Polynomial.X_ne_zero
  have hmap : Ideal.map (algebraMap (Polynomial F) (K.OC C.atInf)) pX =
      Ideal.span {algebraMap (Polynomial F) (K.OC C.atInf) Polynomial.X} := by
    rw [Ideal.map_span, Set.image_singleton]
  have hmap0 : Ideal.map (algebraMap (Polynomial F) (K.OC C.atInf)) pX ≠ ⊥ := by
    rw [hmap, Ne, Ideal.span_singleton_eq_bot]; exact hX
  rw [Risch.G5.intValuation_eq_count w.1 hX, eInf,
    ← Ideal.ramificationIdx'_eq_ramificationIdx (p := pX) w.1.asIdeal hp,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hmap0 w.1.isPrime w.1.ne_bot, hmap]

/-- The same in the function field. -/
lemma val_t (w : K.InfPlace C) :
    w.1.valuation (FF C.atInf) (algebraMap (Polynomial F) (FF C.atInf) Polynomial.X) =
      WithZero.exp (-(eInf C w : ℤ)) := by
  rw [IsScalarTower.algebraMap_apply (Polynomial F) (K.OC C.atInf) (FF C.atInf),
    HeightOneSpectrum.valuation_of_algebraMap, intValuation_t]

/-! ## The basis elements are integral, finitely and at infinity -/

/-- Every element of a `checkMaxAt` basis's span is integral (the span is a finite order). -/
lemma isIntegral_of_checkMaxAt {D : Curve F} [Nontrivial (FF D)] {B : OrderBasis F} {c : MaxCert F}
    (h : checkMaxAt D B c = true) (j : Fin D.n) : IsIntegral (Polynomial F) (B.elemR D j) := by
  have hb := KR.checkMaxAt_basis h
  have : Module.Finite (Polynomial F) (KR.ord hb) := Module.Finite.of_basis (KR.bO hb)
  have hmem : B.elemR D j ∈ KR.ord hb := by
    rw [← Subalgebra.mem_toSubmodule, KR.ord_toSubmodule hb]
    exact Submodule.subset_span ⟨j, rfl⟩
  exact (Algebra.IsIntegral.isIntegral (R := Polynomial F) (⟨_, hmem⟩ : KR.ord hb)).map (KR.ord hb).val

/-- An integral element has valuation `≤ 1` at every height-one prime of `OC`. -/
lemma val_le_one_of_isIntegral {D : Curve F} [Fact (Irreducible D.toPolyK)] [Algebra.IsSeparable (RatFunc F) (FF D)]
    (v : HeightOneSpectrum (K.OC D)) {z : FF D} (hz : IsIntegral (Polynomial F) z) :
    v.valuation (FF D) z ≤ 1 := by
  have : z = algebraMap (K.OC D) (FF D) ⟨z, hz⟩ := rfl
  rw [this]
  exact HeightOneSpectrum.valuation_le_one v _

/-! ## What `checkAccept` gives -/

section Accept

variable {C} {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

lemma accept_checkMax (hA : AC.checkAccept C B mc Bi mci δ = true) : checkMax C B mc = true := by
  unfold AC.checkAccept at hA; simp only [Bool.and_eq_true] at hA; exact hA.1.1.1.1.1.1.1.1

lemma accept_checkMaxAt_inf (hA : AC.checkAccept C B mc Bi mci δ = true) : checkMaxAt C.atInf Bi mci = true := by
  unfold AC.checkAccept at hA; simp only [Bool.and_eq_true] at hA; exact hA.1.1.1.1.1.1.1.2

lemma accept_delta (hA : AC.checkAccept C B mc Bi mci δ = true) (j : Fin C.n) :
    AC.deltaRelJ C.infExp C.n (B.num.getD j []) (lget B.den j) (Bi.num.getD j []) (lget Bi.den j) (δ.getD j 0) =
      true := by
  unfold AC.checkAccept at hA
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hA
  exact hA.2 j j.2

lemma accept_den (hA : AC.checkAccept C B mc Bi mci δ = true) (j : Fin C.n) : lget B.den j ≠ 0 := by
  have h := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at h
  exact (KR.checkMaxAt_basis h.1.1).order.den_ne j j.2

lemma accept_deni (hA : AC.checkAccept C B mc Bi mci δ = true) (j : Fin C.n) : lget Bi.den j ≠ 0 :=
  (KR.checkMaxAt_basis (accept_checkMaxAt_inf hA)).order.den_ne j j.2

end Accept

/-! ## `x^a·w_j ∈ L(m·(x)_∞)` for `a + δ_j ≤ m` -/

lemma xF_atInf_eq : xF C.atInf = algebraMap (Polynomial F) (FF C.atInf) Polynomial.X := by
  rw [xF, ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply]

lemma val_xF_atInf (w : K.InfPlace C) : w.1.valuation (FF C.atInf) (xF C.atInf) = WithZero.exp (-(eInf C w : ℤ)) := by
  rw [xF_atInf_eq, val_t]

lemma xF_atInf_ne_zero : xF C.atInf ≠ 0 := by
  rw [xF_atInf_eq]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (Polynomial F) (FF C.atInf))).2 Polynomial.X_ne_zero

variable {C} {B Bi : OrderBasis F} {mc mci : MaxCert F} {δ : List ℤ}

/-- **L1c.** `x^a·w_j ∈ L(m·(x)_∞)` when `a + δ_j ≤ m`. -/
theorem xpow_elem_mem (hA : AC.checkAccept C B mc Bi mci δ = true) (j : Fin C.n) (a m : ℕ)
    (hm : (a : ℤ) + δ.getD j 0 ≤ m) : xF C ^ a * B.elemR C j ∈ K.LSpace C (m • xInf C) := by
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  rintro (v | w)
  · -- finite places: both factors are integral
    rw [Finsupp.smul_apply, xInf_inl, smul_zero]
    change v.valuation (FF C) _ ≤ _
    rw [map_mul, map_pow]
    have hx : v.valuation (FF C) (xF C) ≤ 1 := by
      apply val_le_one_of_isIntegral
      rw [xF, ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply]
      exact isIntegral_algebraMap
    have hb : v.valuation (FF C) (B.elemR C j) ≤ 1 :=
      val_le_one_of_isIntegral v (isIntegral_of_checkMaxAt hmax.1.1 j)
    calc _ ≤ (1 : WithZero (Multiplicative ℤ)) ^ a * 1 := by gcongr
      _ = WithZero.exp 0 := by simp
  · -- places at infinity: `φ(x) = 1/t`, and `φ(w_j) = t^{−δ_j}·Bi_j` with `Bi_j` integral
    rw [Finsupp.smul_apply, xInf_inr, nsmul_eq_mul]
    change w.1.valuation (FF C.atInf) (K.phiInf C _) ≤ _
    have hd := AC.delta_elem C B Bi j (δ.getD j 0) (accept_delta hA j) (accept_den hA j) (accept_deni hA j)
    rw [← RingHom.congr_fun (phiInf_eq_AC C) (B.elemR C j)] at hd
    have hT : algebraMap (RatFunc F) (FF C.atInf) (RatFunc.X ^ δ.getD j 0) = xF C.atInf ^ δ.getD j 0 := by
      rw [map_zpow₀]; rfl
    rw [hT] at hd
    have hphi : (K.phiInf C) (B.elemR C j) = (xF C.atInf ^ δ.getD j 0)⁻¹ * Bi.elemR C.atInf j := by
      rw [hd, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ (xF_atInf_ne_zero C)), one_mul]; rfl
    have hBi : w.1.valuation (FF C.atInf) (Bi.elemR C.atInf j) ≤ 1 :=
      val_le_one_of_isIntegral w.1 (isIntegral_of_checkMaxAt (accept_checkMaxAt_inf hA) j)
    rw [map_mul, map_pow, K.phiInf_xF, hphi]
    simp only [map_mul, map_pow, map_inv₀, map_zpow₀, val_xF_atInf]
    set e : ℤ := (eInf C w : ℤ)
    calc (WithZero.exp (-e))⁻¹ ^ a * ((WithZero.exp (-e) ^ δ.getD j 0)⁻¹ * w.1.valuation (FF C.atInf) (Bi.elemR C.atInf j))
        ≤ (WithZero.exp (-e))⁻¹ ^ a * ((WithZero.exp (-e) ^ δ.getD j 0)⁻¹ * 1) := by gcongr
      _ = WithZero.exp (((a : ℤ) + δ.getD j 0) * e) := by
        rw [mul_one, ← WithZero.exp_neg, neg_neg, ← WithZero.exp_zsmul, ← WithZero.exp_neg, ← WithZero.exp_nsmul,
          ← WithZero.exp_add]
        congr 1; simp only [smul_eq_mul, nsmul_eq_mul]; ring
      _ ≤ WithZero.exp ((m : ℤ) * e) := by
        rw [WithZero.exp_le_exp]
        exact mul_le_mul_of_nonneg_right hm (by positivity)

/-! ## The elements `x^a·w_j` are independent over `F` -/

lemma xF_eq_algebraMap : xF C = algebraMap (Polynomial F) (FF C) Polynomial.X := by
  rw [xF, ← RatFunc.algebraMap_X, ← IsScalarTower.algebraMap_apply]

/-- **L1c.** For any lengths `N j`, the `x^a·w_j` (`a < N j`) are linearly independent over `F`. -/
theorem indep_xpow_elem (hA : AC.checkAccept C B mc Bi mci δ = true) (N : Fin C.n → ℕ) :
    LinearIndependent F (fun p : (Σ j : Fin C.n, Fin (N j)) => xF C ^ (p.2 : ℕ) * B.elemR C p.1) := by
  have hmax := accept_checkMax hA
  simp only [checkMax, Bool.and_eq_true] at hmax
  have hb := KR.checkMaxAt_basis hmax.1.1
  have hli : LinearIndependent (Polynomial F) (B.elemR C) := by
    rw [← KR.bv_eq_elem hb]; exact KR.bv_indepA hb
  rw [Fintype.linearIndependent_iff]
  intro g hg ⟨j, a⟩
  let P : Fin C.n → Polynomial F := fun j => ∑ b : Fin (N j), Polynomial.C (g ⟨j, b⟩) * Polynomial.X ^ (b : ℕ)
  have hsum : ∑ j, P j • B.elemR C j = 0 := by
    rw [← hg, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow, ← xF_eq_algebraMap, mul_assoc,
      ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hP := (Fintype.linearIndependent_iff.1 hli) P hsum j
  have hc := congrArg (fun q => Polynomial.coeff q (a : ℕ)) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single a (fun b _ hb => if_neg (fun h => hb (Fin.ext h.symm)))
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at hc
  exact hc

end Risch.GC.C5c
