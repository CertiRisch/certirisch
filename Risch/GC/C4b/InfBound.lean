import Risch.GC.C4b.Chain
import Risch.GC.R2Accept

/-!
# ADR 0065 C4b-S2 at infinity, the coordinate step (Trager, thesis pp. 49–50)

On C1's acceptance basis (normal at infinity: `Bi_j = t^{δ_j}·φ(B_j)`): if `t^K·φ(Σ a_j B_j)` is integral over `ℚ[t]`,
then **`deg a_j + δ_j ≤ K`** for every `a_j ≠ 0` (`coord_bound`). The proof is `irreducible_of_checkAccept`'s
coordinate argument (C1): `local_mem`, linear independence of `Bi`, `deg_bound`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4b

open Polynomial CompPoly Risch.GC Risch.GC.AC Risch.GC.K Risch.GC.KR

local notation "κ" => algebraMap (Polynomial ℚ) (RatFunc ℚ)
local notation "tp" => CPolynomial.toPoly

/-- **The coordinate bound at infinity.** -/
theorem coord_bound {C : Curve} {B : OrderBasis} {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : checkAccept C B mc Bi mci δ = true) (a : Fin C.n → Polynomial ℚ) (K : ℕ)
    (hz : IsIntegral (Polynomial ℚ) (algebraMap (RatFunc ℚ) (FF C.atInf) ((RatFunc.X : RatFunc ℚ) ^ K) *
      Risch.GC.AC.phiInf C (∑ j : Fin C.n, a j • B.elemR C j))) :
    ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ K := by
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
      algebraMap (RatFunc ℚ) (FF C.atInf) ((RatFunc.X : RatFunc ℚ) ^ (-(δ.getD j 0))) * Bi.elemR C.atInf j := by
    intro j
    rw [delta_elem C B Bi j _ (hrel j j.2) (hden j) (hdenI j), ← mul_assoc, ← map_mul, ← zpow_add₀ RatFunc.X_ne_zero,
      neg_add_cancel, zpow_zero, map_one, one_mul]
  have hsmulI : ∀ (c : Polynomial ℚ) (x : FF C.atInf), c • x = algebraMap (RatFunc ℚ) (FF C.atInf) (κ c) * x :=
    fun c x => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C.atInf)]
  have hsmulF : ∀ (c : Polynomial ℚ) (x : FF C), c • x = algebraMap (RatFunc ℚ) (FF C) (κ c) * x :=
    fun c x => by rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C)]
  set z := algebraMap (RatFunc ℚ) (FF C.atInf) ((RatFunc.X : RatFunc ℚ) ^ K) *
      Risch.GC.AC.phiInf C (∑ j : Fin C.n, a j • B.elemR C j)
  obtain ⟨hwmem, hw0⟩ := local_mem hloc hp z hz
  obtain ⟨cI, hcI⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial ℚ)).1 hwmem
  set r : Fin C.n → RatFunc ℚ := fun j =>
    κ (tp mci.w) * Risch.GC.K.sigK (κ (a j)) * (RatFunc.X : RatFunc ℚ) ^ (-(δ.getD j 0 - (K : ℤ)))
  have h1 : algebraMap (Polynomial ℚ) (FF C.atInf) (tp mci.w) * z =
      ∑ j : Fin C.n, algebraMap (RatFunc ℚ) (FF C.atInf) (r j) * Bi.elemR C.atInf j := by
    simp only [z, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsmulF, map_mul, phiInf_of, hφB j, IsScalarTower.algebraMap_apply (Polynomial ℚ) (RatFunc ℚ) (FF C.atInf)]
    have hX : (RatFunc.X : RatFunc ℚ) ^ (-(δ.getD j 0 - (K : ℤ))) =
        (RatFunc.X : RatFunc ℚ) ^ K * (RatFunc.X : RatFunc ℚ) ^ (-(δ.getD j 0)) := by
      rw [← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero]; ring_nf
    simp only [r, hX, map_mul]
    ring
  have h2 : (∑ j : Fin C.n, cI j • Bi.elemR C.atInf j) =
      ∑ j : Fin C.n, algebraMap (RatFunc ℚ) (FF C.atInf) (κ (cI j)) * Bi.elemR C.atInf j :=
    Finset.sum_congr rfl fun j _ => hsmulI _ _
  have hexp : ∑ j : Fin C.n, (r j - κ (cI j)) • Bi.elemR C.atInf j = 0 := by
    simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
    rw [← h1, ← h2]
    exact sub_eq_zero.2 hcI.symm
  have hli : LinearIndependent (RatFunc ℚ) (fun j : Fin C.n => Bi.elemR C.atInf j) := by
    have := (Risch.GC.KR.bK hfI).linearIndependent
    rwa [show ⇑(Risch.GC.KR.bK hfI) = fun j => Bi.elemR C.atInf j from funext fun j => by
      rw [Risch.GC.KR.bK_apply, Risch.GC.KR.bv_eq_elem hfI]] at this
  have hcoef : ∀ j : Fin C.n, κ (cI j) = r j := fun j =>
    (sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli) _ hexp j)).symm
  intro j hj
  have := deg_bound hj hw0 (hcoef j)
  linarith

end Risch.GC.C4b

namespace Risch.GC.C4b

open Polynomial CompPoly Risch.GC

/-- C1's `φ` (`AdjoinRoot.lift`) is G3's (`atInf_equiv`): both send `r ∈ ℚ(x)` to `σ(r)` and `y` to `t^{−E}·y`. -/
lemma phiInf_eq (C : Curve) [Fact (Irreducible C.toPolyK)] [Fact (Irreducible C.atInf.toPolyK)] :
    Risch.GC.AC.phiInf C = (Risch.GC.K.phiInf C : FF C →+* FF C.atInf) := by
  refine AdjoinRoot.ringHom_ext ?_ ?_
  · ext r
    simp only [RingHom.comp_apply]
    rw [← AdjoinRoot.algebraMap_eq, Risch.GC.AC.phiInf_of, RingEquiv.coe_toRingHom, Risch.GC.K.phiInf_algebraMap]
  · change Risch.GC.AC.phiInf C (yF C) = Risch.GC.K.phiInf C (yF C)
    rw [Risch.GC.AC.phiInf_y, Risch.GC.K.phiInf_yF, Risch.GC.AC.tInvE, mul_comm]
    congr 1
    rw [xF, ← AdjoinRoot.algebraMap_eq, ← map_pow, ← map_inv₀]

end Risch.GC.C4b
