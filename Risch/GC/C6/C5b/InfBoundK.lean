import Risch.GC.C4b.InfBound

/-!
# ADR 0065 C6-7b: C4b's bound at infinity over `K` (a copy per D-C6b-1 (a)) — from `Risch/GC/C4b/InfBound.lean`

The only part of C5b's chain stated over `ℚ` alone, outside C5b and C5 (the audit in ADR 0065 §23.9):
`coord_bound`, `phiInf_eq`, `accept_facts`, `val_t_one`, `val_sig_le`, `bound_of_val`.
-/

namespace Risch.GC.C4b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial CompPoly Risch.GC Risch.GC.AC Risch.GC.K Risch.GC.KR

local notation "κ" => algebraMap (Polynomial K) (RatFunc K)
local notation "tp" => CPolynomial.toPoly

/-- **The coordinate bound at infinity.** -/
theorem coord_bound {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : checkAccept C B mc Bi mci δ = true) (a : Fin C.n → Polynomial K) (Kn : ℕ)
    (hz : IsIntegral (Polynomial K) (algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ Kn) *
      Risch.GC.AC.phiInf C (∑ j : Fin C.n, a j • B.elemR C j))) :
    ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ Kn := by
  classical
  have h := hA
  unfold checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmax, hloc⟩, hp⟩, hlen⟩, hδ0⟩, hδi⟩, hone0⟩, hone⟩, hrel⟩ := h
  have hval : C.Valid = true := by
    have := hmax; simp only [checkMax, checkMaxAt, Bool.and_eq_true] at this
    exact this.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  obtain ⟨hn2, hl⟩ := hval
  haveI : Nontrivial (FF C) := Risch.GC.KR.nontrivial_FF C hl (by omega)
  have hlI : C.atInf.low.length = C.atInf.n := by simp [Curve.atInf, hl]
  haveI : Nontrivial (FF C.atInf) := Risch.GC.KR.nontrivial_FF C.atInf hlI (by show 1 ≤ C.n; omega)
  have hfB := Risch.GC.KR.checkMaxAt_basis (show checkMaxAt C B mc = true by
    simp only [checkMax, Bool.and_eq_true] at hmax; exact hmax.1.1)
  have hfI := Risch.GC.KR.checkMaxAt_basis hloc
  have hden : ∀ j : Fin C.n, lget B.den j ≠ 0 := fun j => hfB.order.den_ne j j.2
  have hdenI : ∀ j : Fin C.n, lget Bi.den j ≠ 0 := fun j => hfI.order.den_ne j j.2
  have hφB : ∀ j : Fin C.n, Risch.GC.AC.phiInf C (B.elemR C j) =
      algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j := by
    intro j
    rw [delta_elem C B Bi j _ (hrel j j.2) (hden j) (hdenI j), ← mul_assoc, ← map_mul, ← zpow_add₀ RatFunc.X_ne_zero,
      neg_add_cancel, zpow_zero, map_one, one_mul]
  have hsmulI : ∀ (c : Polynomial K) (x : FF C.atInf), c • x = algebraMap (RatFunc K) (FF C.atInf) (κ c) * x :=
    fun c x => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
  have hsmulF : ∀ (c : Polynomial K) (x : FF C), c • x = algebraMap (RatFunc K) (FF C) (κ c) * x :=
    fun c x => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C)]
  set z := algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ Kn) *
      Risch.GC.AC.phiInf C (∑ j : Fin C.n, a j • B.elemR C j)
  obtain ⟨hwmem, hw0⟩ := local_mem hloc hp z hz
  obtain ⟨cI, hcI⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial K)).1 hwmem
  set r : Fin C.n → RatFunc K := fun j =>
    κ (tp mci.w) * Risch.GC.K.sigK (κ (a j)) * (RatFunc.X : RatFunc K) ^ (-(δ.getD j 0 - (Kn : ℤ)))
  have h1 : algebraMap (Polynomial K) (FF C.atInf) (tp mci.w) * z =
      ∑ j : Fin C.n, algebraMap (RatFunc K) (FF C.atInf) (r j) * Bi.elemR C.atInf j := by
    simp only [z, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsmulF, map_mul, phiInf_of, hφB j, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
    have hX : (RatFunc.X : RatFunc K) ^ (-(δ.getD j 0 - (Kn : ℤ))) =
        (RatFunc.X : RatFunc K) ^ Kn * (RatFunc.X : RatFunc K) ^ (-(δ.getD j 0)) := by
      rw [← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]; ring_nf
    simp only [r, hX, map_mul]
    ring
  have h2 : (∑ j : Fin C.n, cI j • Bi.elemR C.atInf j) =
      ∑ j : Fin C.n, algebraMap (RatFunc K) (FF C.atInf) (κ (cI j)) * Bi.elemR C.atInf j :=
    Finset.sum_congr rfl fun j _ => hsmulI _ _
  have hexp : ∑ j : Fin C.n, (r j - κ (cI j)) • Bi.elemR C.atInf j = 0 := by
    simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← h1, ← h2]
    exact sub_eq_zero.2 hcI.symm
  have hli : LinearIndependent (RatFunc K) (fun j : Fin C.n => Bi.elemR C.atInf j) := by
    have := (Risch.GC.KR.bK hfI).linearIndependent
    rwa [show ⇑(Risch.GC.KR.bK hfI) = fun j => Bi.elemR C.atInf j from funext fun j => by
      rw [Risch.GC.KR.bK_apply, Risch.GC.KR.bv_eq_elem hfI]] at this
  have hcoef : ∀ j : Fin C.n, κ (cI j) = r j := fun j =>
    (sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli) _ hexp j)).symm
  intro j hj
  have := deg_bound hj hw0 (hcoef j)
  linarith

end Risch.GC.C4b.OverK

namespace Risch.GC.C4b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Polynomial CompPoly Risch.GC

/-- C1's `φ` (`AdjoinRoot.lift`) is G3's (`atInf_equiv`): both send `r ∈ K(x)` to `σ(r)` and `y` to `t^{−E}·y`. -/
lemma phiInf_eq (C : Curve K) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)] :
    Risch.GC.AC.phiInf C = (Risch.GC.K.phiInf C : FF C →+* FF C.atInf) := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · ext r
    simp only [RingHom.comp_apply]
    rw [← AdjoinRoot.algebraMap_eq, Risch.GC.AC.phiInf_of, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_algebraMap]
  · change Risch.GC.AC.phiInf C (yF C) = Risch.GC.K.phiInf C (yF C)
    rw [Risch.GC.AC.phiInf_y, Risch.GC.K.phiInf_yF, Risch.GC.AC.tInvE, mul_comm]
    congr 1
    rw [xF, ← AdjoinRoot.algebraMap_eq, ← map_pow, ← map_inv₀]



section Accept

variable {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}

/-- The pieces of C1's acceptance certificate used here. -/
lemma accept_facts (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    2 ≤ C.n ∧ checkMaxAt C.atInf Bi mci = true ∧
      (∀ j : Fin C.n, Risch.GC.AC.phiInf C (B.elemR C j) =
        algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j) ∧
      ∀ j : Fin C.n, IsIntegral (Polynomial K) (Bi.elemR C.atInf j) := by
  classical
  have h := hA
  unfold Risch.GC.AC.checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmax, hloc⟩, hp⟩, hlen⟩, hδ0⟩, hδi⟩, hone0⟩, hone⟩, hrel⟩ := h
  have hval : C.Valid = true := by
    have := hmax; simp only [checkMax, checkMaxAt, Bool.and_eq_true] at this
    exact this.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  obtain ⟨hn2, hl⟩ := hval
  haveI : Nontrivial (FF C) := Risch.GC.KR.nontrivial_FF C hl (by omega)
  have hlI : C.atInf.low.length = C.atInf.n := by simp [Curve.atInf]
  haveI : Nontrivial (FF C.atInf) := Risch.GC.KR.nontrivial_FF C.atInf hlI (by show 1 ≤ C.n; omega)
  have hfB := Risch.GC.KR.checkMaxAt_basis (show checkMaxAt C B mc = true by
    simp only [checkMax, Bool.and_eq_true] at hmax; exact hmax.1.1)
  have hfI := Risch.GC.KR.checkMaxAt_basis hloc
  refine ⟨hn2, hloc, fun j => ?_, fun j => ?_⟩
  · rw [Risch.GC.AC.delta_elem C B Bi j _ (hrel j j.2) (hfB.order.den_ne j j.2) (hfI.order.den_ne j j.2), ← mul_assoc, ← map_mul,
      ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel, zpow_zero, map_one, one_mul]
  · have hm := Risch.GC.KR.bv_mem C.atInf hloc j
    rw [Risch.GC.KR.bv_eq_elem hfI] at hm
    haveI : Module.Finite (Polynomial K) (Risch.GC.KR.ord hfI) := Module.Finite.of_basis (Risch.GC.KR.bO hfI)
    exact (Algebra.IsIntegral.isIntegral (R := Polynomial K)
      (⟨_, hm⟩ : Risch.GC.KR.ord hfI)).map (Risch.GC.KR.ord hfI).val

end Accept

section ValBound

open IsDedekindDomain

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)]

local notation "tI" => algebraMap (RatFunc K) (FF C.atInf) (RatFunc.X : RatFunc K)

/-- At a prime of `O_∞` not containing `t`, `t` is a unit. -/
lemma val_t_one (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf))
    (hQ : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X ∉ Q.asIdeal) :
    Q.valuation (FF C.atInf) tI = 1 := by
  have h : tI = algebraMap (Risch.GC.K.OC C.atInf) (FF C.atInf)
      (algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf),
      RatFunc.algebraMap_X]
  rw [h, HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff]
  exact hQ

/-- At such a prime, `σ(a) = a(1/t)` has no pole. -/
lemma val_sig_le (Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf))
    (hQ : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X ∉ Q.asIdeal) (a : Polynomial K) :
    Q.valuation (FF C.atInf) (algebraMap (RatFunc K) (FF C.atInf)
      (Risch.GC.K.sigK (algebraMap (Polynomial K) (RatFunc K) a))) ≤ 1 := by
  have h := congrArg (algebraMap (RatFunc K) (FF C.atInf)) (Risch.GC.K.sigG_rev a a.natDegree le_rfl)
  rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at h
  have h1 := HeightOneSpectrum.valuation_le_one (K := FF C.atInf) Q
    (⟨_, (integralClosure (Polynomial K) (FF C.atInf)).algebraMap_mem (∑ j ∈ Finset.range (a.natDegree + 1),
      Polynomial.C (a.coeff (a.natDegree - j)) * X ^ j)⟩ : Risch.GC.K.OC C.atInf)
  change Q.valuation (FF C.atInf) (algebraMap (Polynomial K) (FF C.atInf) (∑ j ∈ Finset.range (a.natDegree + 1),
      Polynomial.C (a.coeff (a.natDegree - j)) * X ^ j)) ≤ 1 at h1
  rw [h, map_mul, map_pow, val_t_one Q hQ, one_pow, one_mul] at h1
  exact h1


/-- **The bound from the valuations at infinity:** if `v_p(Σ a_j B_j) ≤ v_p(x^Kn)` at every infinite place, then
`deg a_j + δ_j ≤ Kn` for every `a_j ≠ 0`. -/
theorem bound_of_val {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (a : Fin C.n → Polynomial K) (Kn : ℕ)
    (hv : ∀ p : Risch.GC.K.InfPlace C, Risch.GC.K.Place.val C (.inr p) (∑ j : Fin C.n, a j • B.elemR C j) ≤
      Risch.GC.K.Place.val C (.inr p) (xF C ^ Kn)) :
    ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ Kn := by
  classical
  obtain ⟨-, -, hφB, hBint⟩ := accept_facts hA
  refine coord_bound hA a Kn ?_
  set w := ∑ j : Fin C.n, a j • B.elemR C j
  set z := algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ Kn) * Risch.GC.AC.phiInf C w
  have htI : tI ≠ 0 := (_root_.map_ne_zero _).2 RatFunc.X_ne_zero
  have hval : ∀ Q : HeightOneSpectrum (Risch.GC.K.OC C.atInf), Q.valuation (FF C.atInf) z ≤ 1 := by
    intro Q
    by_cases hX : algebraMap (Polynomial K) (Risch.GC.K.OC C.atInf) Polynomial.X ∈ Q.asIdeal
    · have h := hv ⟨Q, hX⟩
      simp only [Risch.GC.K.Place.val, map_pow, Risch.GC.K.phiInf_xF] at h
      have hxt : xF C.atInf = tI := rfl
      rw [hxt, map_inv₀, inv_pow] at h
      have hQt : Q.valuation (FF C.atInf) tI ≠ 0 := (Valuation.ne_zero_iff _).2 htI
      simp only [z, map_mul, map_pow, phiInf_eq]
      calc Q.valuation (FF C.atInf) tI ^ Kn * Q.valuation (FF C.atInf) (Risch.GC.K.phiInf C w)
          ≤ Q.valuation (FF C.atInf) tI ^ Kn * (Q.valuation (FF C.atInf) tI ^ Kn)⁻¹ := by gcongr
        _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hQt)
    · have hsum : Risch.GC.AC.phiInf C w = ∑ j : Fin C.n,
          algebraMap (RatFunc K) (FF C.atInf) (Risch.GC.K.sigK (algebraMap (Polynomial K) (RatFunc K) (a j))) *
            (algebraMap (RatFunc K) (FF C.atInf) ((RatFunc.X : RatFunc K) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j) := by
        simp only [w, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C),
          Risch.GC.AC.phiInf_of, hφB j]
      simp only [z, map_mul, map_pow, val_t_one Q hX, one_pow, one_mul, hsum]
      refine Valuation.map_sum_le _ fun j _ => ?_
      rw [map_mul, map_mul, map_zpow₀, map_zpow₀, val_t_one Q hX, one_zpow, one_mul]
      exact mul_le_one' (val_sig_le Q hX _)
        (HeightOneSpectrum.valuation_le_one (K := FF C.atInf) Q (⟨_, hBint j⟩ : Risch.GC.K.OC C.atInf))
  obtain ⟨o, ho⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := Risch.GC.K.OC C.atInf) (FF C.atInf) z hval
  rw [← ho]
  exact o.2

end ValBound

end Risch.GC.C4b.OverK
