import Risch.AlgC.M2.RB.RemDefs
import Risch.AlgC.M1.RunRem
import Risch.AlgC.M1.Anti
import Risch.GCInt5b.Trace

/-!
# ADR 0058 part B, B4: M2-S18's evaluation lemmas (`ℚ[x][z]` read at `z = ρ`)

`evZ R ρ : ℚ[x][z] →+* L` reads `a(x, z)` at `x = R.x`, `z = ρ`: on `zLift` it is `cval ρ`, on `zqOf`
it is `R.kx ρ`, it commutes with the `x`-derivative (`dxZ`, `ρ` a constant), and at a root of `μ` it
does not see the reduction modulo `μ`. The sum over the distinct roots of a monic separable `μ` is
the trace `trQ` (`Risch.Run.powerSumsQ_spec`).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

variable {J : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `a ↦ a(x, ρ)`, `ℚ[x][z] → L`. -/
noncomputable def evZ (R : AlgReal J Ck L) (ρ : Ck) : ZQ →+* L :=
  (Polynomial.eval₂RingHom (vxHom R) (algebraMap Ck L ρ)).comp CPolynomial.toPolyRingHom

lemma evZ_apply (R : AlgReal J Ck L) (ρ : Ck) (a : ZQ) :
    evZ R ρ a = (tp a).eval₂ (vxHom R) (algebraMap Ck L ρ) := rfl

lemma evZ_C (R : AlgReal J Ck L) (ρ : Ck) (a : PQ) : evZ R ρ (CPolynomial.C a) = R.vx a := by
  rw [evZ_apply, CPolynomial.C_toPoly, eval₂_C, vxHom_apply]

lemma evZ_X (R : AlgReal J Ck L) (ρ : Ck) : evZ R ρ CPolynomial.X = algebraMap Ck L ρ := by
  rw [evZ_apply, CPolynomial.X_toPoly, eval₂_X]

lemma tp_zLift (c : PQ) : tp (zLift c) = (tp c).map pCHom := by
  rw [zLift, CPolynomial.toPoly_mapRingHom]

lemma vx_pCHom (R : AlgReal J Ck L) (q : ℚ) : vxHom R (pCHom q) = algebraMap ℚ L q := by
  rw [vxHom_apply]
  simp [pCHom, pC, AlgReal.vx, CPolynomial.C_toPoly]

lemma vxHom_comp_pCHom (R : AlgReal J Ck L) : (vxHom R).comp pCHom = algebraMap ℚ L :=
  RingHom.ext_rat _ _

lemma algebraMap_comp_Q : (algebraMap Ck L).comp (algebraMap ℚ Ck) = algebraMap ℚ L :=
  RingHom.ext_rat _ _

lemma evZ_zLift (R : AlgReal J Ck L) (ρ : Ck) (c : PQ) :
    evZ R ρ (zLift c) = algebraMap Ck L (cval ρ c) := by
  rw [evZ_apply, tp_zLift, eval₂_map, vxHom_comp_pCHom, cval, Polynomial.hom_eval₂, algebraMap_comp_Q]

lemma vx_X_pow (R : AlgReal J Ck L) (j : ℕ) : R.vx ((CPolynomial.X : PQ) ^ j) = R.x ^ j := by
  simp [AlgReal.vx, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]

lemma evZ_zqOf (R : AlgReal J Ck L) (ρ : Ck) (a : List PQ) : evZ R ρ (zqOf a) = R.kx ρ a := by
  rw [zqOf, map_list_sum, List.map_map, Risch.GC.list_sum_range, AlgReal.kx]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, map_mul, evZ_zLift, evZ_C, vx_X_pow]

lemma evZ_eq_sum (R : AlgReal J Ck L) (ρ : Ck) (a : ZQ) :
    evZ R ρ a = ∑ i ∈ Finset.range (a.natDegree + 1), R.vx (a.coeff i) * algebraMap Ck L ρ ^ i := by
  rw [evZ_apply, eval₂_eq_sum_range, ← CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CPolynomial.toPoly_coeff, vxHom_apply]

/-- `dxZ` is the derivative at `z = ρ` (`ρ` is a constant). -/
lemma evZ_dxZ_E (hS : checkEis J.C (eisOf J.C) = true) (R : AlgReal J Ck L) (ρ : Ck) (a : ZQ) :
    evZ R ρ (dxZ a) = (evZ R ρ a)′ := by
  conv_rhs => rw [evZ_eq_sum, map_sum]
  rw [dxZ, map_list_sum, List.map_map, Risch.GC.list_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hρ : (algebraMap Ck L ρ ^ i)′ = 0 := by rw [← map_pow]; exact R.const _
  simp only [Function.comp_apply, map_mul, map_pow, evZ_C, evZ_X, Derivation.leibniz, hρ,
    smul_zero, zero_add, smul_eq_mul, vx_derivative_E hS R]
  ring

lemma evZ_dxZ (hS : superM1 J.C = true) (R : AlgReal J Ck L) (ρ : Ck) (a : ZQ) :
    evZ R ρ (dxZ a) = (evZ R ρ a)′ :=
  evZ_dxZ_E (checkEis_eisOf _ hS) R ρ a

lemma zLift_monic {μ : PQ} (hμ : (tp μ).Monic) : (zLift μ).monic := by
  rw [CPolynomial.monic_toPoly_iff, tp_zLift]; exact hμ.map _

lemma evZ_zLift_root (R : AlgReal J Ck L) {ρ : Ck} {μ : PQ} (hρ : cval ρ μ = 0) :
    evZ R ρ (zLift μ) = 0 := by
  rw [evZ_zLift, hρ, map_zero]

/-- At a root of `μ`, reduction modulo `μ` is invisible. -/
lemma evZ_modByMonic (R : AlgReal J Ck L) {ρ : Ck} {μ : PQ} (hμ : (tp μ).Monic) (hρ : cval ρ μ = 0)
    (a : ZQ) : evZ R ρ (a.modByMonic (zLift μ)) = evZ R ρ a := by
  have hm := zLift_monic hμ
  have h := Polynomial.modByMonic_add_div (tp a) (tp (zLift μ))
  conv_rhs => rw [evZ_apply, ← h]
  rw [evZ_apply, CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ hm, eval₂_add, eval₂_mul,
    ← evZ_apply R ρ (zLift μ), evZ_zLift_root R hρ, zero_mul, add_zero]

lemma cval_of_mem_rootsZ {μ : PQ} (hμ : μ ≠ 0) {ρ : Ck} (h : ρ ∈ rootsZ Ck μ) : cval ρ μ = 0 :=
  (mem_rootsZ hμ ρ).1 h

/-- **The root sum is the trace** (`μ` monic and separable). -/
lemma sum_evZ (R : AlgReal J Ck L) {μ : PQ} (hμ : (tp μ).Monic) (hsep : (tp μ).Separable) (a : ZQ) :
    ∑ ρ ∈ rootsZ Ck μ, evZ R ρ a = R.vx (trQ μ a) := by
  classical
  have hμ0 : μ ≠ 0 := fun h0 => hμ.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  have hnq : (tp μ).natDegree = μ.natDegree := (CPolynomial.natDegree_toPoly _).symm
  set d := μ.natDegree with hd
  set r := a.modByMonic (zLift μ) with hr
  -- `r` has degree `< d`
  have hrd : (tp r).natDegree < d ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · exact Or.inr h0
    left
    have hm := zLift_monic hμ
    rw [hr, CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ hm, tp_zLift]
    have hq1 : tp (zLift μ) ≠ 1 := fun h1 => by
      have := congrArg natDegree h1
      rw [tp_zLift, hμ.natDegree_map, natDegree_one] at this
      omega
    rw [tp_zLift] at hq1
    have := natDegree_modByMonic_lt (tp a) (hμ.map pCHom) hq1
    rwa [hμ.natDegree_map, hnq] at this
  rcases hrd with hlt | hd0
  swap
  · have h1 : tp μ = 1 := eq_one_of_monic_natDegree_zero hμ (by rw [hnq]; exact hd0)
    have he : rootsZ Ck μ = ∅ := by
      simp [rootsZ, h1]
    rw [he, Finset.sum_empty, trQ, ← hd, hd0]
    simp [AlgReal.vx]
  have hpt : ∀ ρ ∈ rootsZ Ck μ, evZ R ρ a =
      ∑ i ∈ Finset.range d, R.vx (r.coeff i) * algebraMap Ck L ρ ^ i := by
    intro ρ hρ
    rw [← evZ_modByMonic R hμ (cval_of_mem_rootsZ hμ0 hρ) a, ← hr, evZ_apply,
      eval₂_eq_sum_range' _ hlt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CPolynomial.toPoly_coeff, vxHom_apply]
  have hnodup := nodup_roots (hsep.map (f := algebraMap ℚ Ck))
  have hRq0 : tp μ ≠ 0 := hμ.ne_zero
  have hpow : ∀ i < d, ∑ ρ ∈ rootsZ Ck μ, algebraMap Ck L ρ ^ i =
      algebraMap ℚ L ((Risch.Run.powerSumsC μ).getD i 0) := by
    intro i hi
    have hps := Risch.Run.powerSumsQ_spec (C := Ck) (tp μ) hRq0 i (by rw [hnq]; exact hi)
    rw [rootsZ, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup.dedup,
      Risch.Run.powerSumsC_eq, IsScalarTower.algebraMap_apply ℚ Ck L,
      show algebraMap ℚ Ck ((Risch.Run.powerSumsQ (tp μ) (tp μ).natDegree).getD i 0) =
        (((Risch.Run.powerSumsQ (tp μ) (tp μ).natDegree).getD i 0 : ℚ) : Ck) from (eq_ratCast _ _),
      hps, Risch.Run.mpsum, map_multiset_sum, Multiset.map_map]
    simp
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm, trQ, ← vxHom_apply, map_list_sum, List.map_map,
    Risch.GC.list_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum, hpow i (Finset.mem_range.1 hi)]
  simp only [Function.comp_apply, map_mul, vxHom_apply, ← hr]
  rw [show R.vx (pC ((Risch.Run.powerSumsC μ).getD i 0)) = algebraMap ℚ L ((Risch.Run.powerSumsC μ).getD i 0)
    by simp [AlgReal.vx, pC, CPolynomial.C_toPoly]]
  ring


end Risch.AlgC.M2
