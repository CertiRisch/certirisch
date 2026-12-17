import Risch.GC.C6.C5c5.NonWeierI

/-!
# ADR 0065 C6-7de (C5c-5 over `K`, a copy of `Risch.GC.C5c`'s file), L8-C (part 3a): every branch at a generic `A` is `ε_A`'s

A branch `W` (C5b's `BranchSpec`) gives a ring hom `ψ_W : O → K⟦s⟧`, `z ↦ Σⱼ zⱼ(x_A + s)·Wⱼ`; then `ψ_W(y)` is a root of
`F(x_A + s, ·)` with constant term `y_A`, so it is `branchA` (Hensel's uniqueness), and `dᵢwᵢ = Σᵣ nᵢᵣyʳ` makes
`W = WA` (`branch_eq_WA`). Hence `taylorCK`'s `branchCK` is `WA` (`branchC_eq_WA`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open CompPoly Risch Risch.GC Risch.GC.C5b.OverK Risch.GC.K Polynomial
open Risch.GC.C5b (TabAlg holoIdxC)

local notation "tp" => CPolynomial.toPoly

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true)

/-- A branch's homomorphism on C1's table algebra. -/
noncomputable def psiTab (W : Fin C.n → PowerSeries K) (hW : BranchSpec xA (C := C) (mc := mc) a W) :
    TabAlg (tab1 hA) →+* PowerSeries K where
  toFun u := ∑ i, atAHom xA (TabAlg.coord u i) * W i
  map_one' := by
    simp only [TabAlg.coord_one]
    rw [Finset.sum_eq_single (tab1 hA).z (fun b _ hb => by rw [if_neg hb, map_zero, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, map_one, one_mul]
    exact hW.2.1 _
  map_mul' u v := by
    simp only [TabAlg.coord_mul, map_sum, map_mul, Finset.sum_mul]
    have hab : ∀ i j : Fin C.n, ∑ m, atAHom xA ((tab1 hA).T i j m) * W m = W i * W j := fun i j =>
      (hW.2.2 i j).symm
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hab i j
    calc ∑ m, atAHom xA (TabAlg.coord u i) * atAHom xA (TabAlg.coord v j) * atAHom xA ((tab1 hA).T i j m) * W m
        = atAHom xA (TabAlg.coord u i) * atAHom xA (TabAlg.coord v j) *
            ∑ m, atAHom xA ((tab1 hA).T i j m) * W m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
      _ = _ := by rw [this]; ring
  map_zero' := by simp
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]

/-- **A branch's homomorphism on `O`.** -/
noncomputable def psiO (W : Fin C.n → PowerSeries K) (hW : BranchSpec xA (C := C) (mc := mc) a W) :
    Risch.GC.K.OC C →+* PowerSeries K := (psiTab hA xA a W hW).comp (coordO hA)

variable (W : Fin C.n → PowerSeries K) (hW : BranchSpec xA (C := C) (mc := mc) a W)

lemma psiO_algebraMap (q : K[X]) : psiO hA xA a W hW (algebraMap K[X] (Risch.GC.K.OC C) q) = atAHom xA q := by
  rw [psiO, RingHom.comp_apply, coordO_algebraMap, Algebra.algebraMap_eq_smul_one]
  show ∑ i, atAHom xA (TabAlg.coord (q • (1 : TabAlg (tab1 hA))) i) * W i = _
  simp only [TabAlg.coord_smul, TabAlg.coord_one, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (tab1 hA).z (fun b _ hb => by rw [if_neg hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl,
    show (tab1 hA).z = ⟨0, n_pos_of_accept hA⟩ from rfl, hW.2.1 (n_pos_of_accept hA), mul_one]

lemma psiO_elemR (i : Fin C.n) : psiO hA xA a W hW ⟨B.elemR C i, elemR_mem_OC hA i⟩ = W i := by
  have h : InBK C B (B.elemR C i) (fun j => if j = i then 1 else 0) := by
    unfold InBK
    rw [Finset.sum_eq_single i (fun b _ hb => by simp only [if_neg hb, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true, one_smul]
  rw [psiO, RingHom.comp_apply, coordO_eq hA h]
  show ∑ j, atAHom xA (TabAlg.coord (TabAlg.ofCoord _ : TabAlg (tab1 hA)) j) * W j = _
  simp only [TabAlg.coord_ofCoord]
  rw [Finset.sum_eq_single i (fun b _ hb => by rw [if_neg hb, map_zero, zero_mul])
    (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, map_one, one_mul]

lemma cc_psiO (z : Risch.GC.K.OC C) :
    PowerSeries.constantCoeff (psiO hA xA a W hW z) = chiA hA xA a hPA z := by
  show PowerSeries.constantCoeff (∑ i, atAHom xA (TabAlg.coord (coordO hA z) i) * W i) =
    ∑ i, (TabAlg.coord (coordO hA z) i).eval xA * a.getD i 0
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, atAHom_apply, cc_atA, hW.1 i]

include hA in
lemma curve_eq_O : C.toPoly.eval₂ (algebraMap K[X] (Risch.GC.K.OC C)) ⟨yF C, yF_mem_OC⟩ = 0 := by
  apply Subtype.ext
  have h := Polynomial.hom_eval₂ C.toPoly (algebraMap K[X] (Risch.GC.K.OC C)) (Risch.GC.K.OC C).val.toRingHom
    ⟨yF C, yF_mem_OC⟩
  rw [ZeroMemClass.coe_zero]
  exact h.trans (Risch.GC.K.eval₂_curve_yF C)

lemma elemR_mul_den_O (i : Fin C.n) :
    (⟨B.elemR C i, elemR_mem_OC hA i⟩ : Risch.GC.K.OC C) * algebraMap K[X] (Risch.GC.K.OC C) (tp (lget B.den i)) =
      ∑ r ∈ Finset.range C.n, algebraMap K[X] (Risch.GC.K.OC C) (tp (lget (B.num.getD i []) r)) *
        ⟨yF C, yF_mem_OC⟩ ^ r := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, AddSubmonoidClass.coe_finset_sum]
  exact elemR_mul_den hA i

set_option synthInstance.maxHeartbeats 200000 in
include hW in
/-- **Every branch at a generic `A` is `WA`.** -/
theorem branch_eq_WA (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0)
    (hfy : Risch.AlgC.M4.evalAt (derivative C.toPoly) xA (yA hA xA a hPA) ≠ 0) :
    W = WA xA B (Risch.AlgC.M4.branchA C xA (yA hA xA a hPA)) := by
  set ψ := psiO hA xA a W hW
  set Y' := ψ ⟨yF C, yF_mem_OC⟩
  have hcomp : ψ.comp (algebraMap K[X] (Risch.GC.K.OC C)) = atAHom xA := RingHom.ext (psiO_algebraMap hA xA a W hW)
  have hY' : Risch.AlgC.M4.evalSerL C.toPoly (PowerSeries.C xA + PowerSeries.X) Y' = 0 := by
    have h := congrArg ψ (curve_eq_O hA)
    rw [Polynomial.hom_eval₂, hcomp, map_zero] at h
    rw [Risch.AlgC.M4.evalSerL, Polynomial.eval_map]
    exact h
  have hY'0 : PowerSeries.constantCoeff Y' = yA hA xA a hPA := cc_psiO hA xA a hPA W hW _
  have hYY : Y' = Risch.AlgC.M4.branchA C xA (yA hA xA a hPA) :=
    Risch.AlgC.M4.branchA_unique C xA _ (evalAt_yA hA xA a hPA) hfy Y' hY' hY'0
  funext i
  have h := congrArg ψ (elemR_mul_den_O hA i)
  rw [map_mul, map_sum, psiO_elemR, psiO_algebraMap] at h
  simp only [map_mul, map_pow] at h
  have hc : PowerSeries.constantCoeff (atAK xA (tp (lget B.den i))) ≠ 0 := by
    rw [cc_atA]; exact hden i
  rw [WA, ← hYY, PowerSeries.eq_mul_inv_iff_mul_eq hc]
  refine h.trans (Finset.sum_congr rfl fun r _ => ?_)
  exact congrArg (· * Y' ^ r) (psiO_algebraMap hA xA a W hW _)

/-- **`taylorCK`'s branch is `WA`** at a generic `A`. -/
theorem branchC_eq_WA (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0)
    (hfy : Risch.AlgC.M4.evalAt (derivative C.toPoly) xA (yA hA xA a hPA) ≠ 0) :
    branchCK C.n mc xA a = WA xA B (Risch.AlgC.M4.branchA C xA (yA hA xA a hPA)) := by
  obtain ⟨hY, hY0⟩ := Risch.AlgC.M4.branchA_spec C xA (yA hA xA a hPA) (evalAt_yA hA xA a hPA) hfy
  have hex : ∃ W : Fin C.n → PowerSeries K, BranchSpec xA (C := C) (mc := mc) a W :=
    ⟨_, branchSpec_WA hA xA a hPA _ hY hden hY0⟩
  unfold branchCK
  split_ifs with h
  · exact branch_eq_WA hA xA a hPA _ h.choose_spec hden hfy
  · exact absurd hex h

end Risch.GC.C5c.OverK
