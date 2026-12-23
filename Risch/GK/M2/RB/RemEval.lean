import Risch.AlgC.M2.RB.RemEval
import Risch.GK.M2.RB.RemDefs
import Risch.GK.M1.Anti

/-!
# ADR 0065 GK group 4 (over a field `K`): M2-S18's evaluation lemmas (`K[x][z]` read at `z = ρ`)

Ported from `Risch/AlgC/M2/RB/RemEval.lean` (ADR 0065 §28.49, route R): `evZ` and the lemmas class C's completeness
proof uses (`evZ_apply`, `evZ_C`, `evZ_X`, `tp_zLift`, `vxHom_comp_pCHom`, `algebraMap_comp_Q`, `evZ_zLift`,
`vx_X_pow`, `evZ_zqOf`, `evZ_eq_sum`, `zLift_monic`, `evZ_zLift_root`, `evZ_modByMonic`, `cval_of_mem_rootsZ`,
`sum_evZ`), over a realization `AlgRealK` with constants `Ck` a `K`-algebra and `IsScalarTower K Ck L` (which replaces
`RingHom.ext_rat` in `vxHom_comp_pCHom`, `algebraMap_comp_Q`); `cval`, `rootsZ` become D-K0's `cvalK`, `rootsZK`,
the power sums `Risch.GK.Run.powerSumsQ_spec`. Same proofs otherwise. `evZ_dxZ*` (on `superM1`/Eisenstein curves)
are not in the run's closure and are not ported. Reused twin: `Risch.GK.M1.vxHom`. The ℚ file is unchanged.
-/

namespace Risch.GK.M2

open Risch Risch.GC Risch.AlgCK Risch.GK.GCInt CompPoly Risch.GK.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false
set_option autoImplicit false

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable {J : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

/-- `a ↦ a(x, ρ)`, `K[x][z] → L`. -/
noncomputable def evZ (R : AlgRealK J Ck L) (ρ : Ck) : ZQ K →+* L :=
  (Polynomial.eval₂RingHom (vxHom R) (algebraMap Ck L ρ)).comp CPolynomial.toPolyRingHom

lemma evZ_apply (R : AlgRealK J Ck L) (ρ : Ck) (a : ZQ K) :
    evZ R ρ a = (tp a).eval₂ (vxHom R) (algebraMap Ck L ρ) := rfl

lemma evZ_C (R : AlgRealK J Ck L) (ρ : Ck) (a : Poly K) : evZ R ρ (CPolynomial.C a) = R.vx a := by
  rw [evZ_apply, CPolynomial.C_toPoly, eval₂_C, vxHom_apply]; rfl

lemma evZ_X (R : AlgRealK J Ck L) (ρ : Ck) : evZ R ρ CPolynomial.X = algebraMap Ck L ρ := by
  rw [evZ_apply, CPolynomial.X_toPoly, eval₂_X]

omit [IsAlgClosed Ck] [IsScalarTower K Ck L] in
lemma vxHom_vx (R : AlgRealK J Ck L) (p : Poly K) : vxHom R p = R.vx p := rfl

lemma tp_zLift (c : Poly K) : tp (zLift c) = (tp c).map pCHom := by
  rw [zLift, CPolynomial.toPoly_mapRingHom]

omit [IsScalarTower K Ck L] in
lemma vxHom_comp_pCHom (R : AlgRealK J Ck L) : (vxHom R).comp pCHom = algebraMap K L := by
  ext q
  simp [vxHom_apply, pCHom, pCK, CPolynomial.C_toPoly]

lemma algebraMap_comp_Q : (algebraMap Ck L).comp (algebraMap K Ck) = algebraMap K L :=
  (IsScalarTower.algebraMap_eq K Ck L).symm

lemma evZ_zLift (R : AlgRealK J Ck L) (ρ : Ck) (c : Poly K) :
    evZ R ρ (zLift c) = algebraMap Ck L (cvalK ρ c) := by
  rw [evZ_apply, tp_zLift, eval₂_map, vxHom_comp_pCHom, cvalK, Polynomial.hom_eval₂, algebraMap_comp_Q]

omit [IsScalarTower K Ck L] in
lemma vx_X_pow (R : AlgRealK J Ck L) (j : ℕ) : R.vx ((CPolynomial.X : Poly K) ^ j) = R.x ^ j := by
  simp [AlgRealK.vx, CPolynomial.toPoly_pow, CPolynomial.X_toPoly]

lemma evZ_zqOf (R : AlgRealK J Ck L) (ρ : Ck) (a : List (Poly K)) : evZ R ρ (zqOf a) = R.kx ρ a := by
  rw [zqOf, map_list_sum, List.map_map, Risch.GC.list_sum_range, AlgRealK.kx]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply, map_mul, evZ_zLift, evZ_C, vx_X_pow]

lemma evZ_eq_sum (R : AlgRealK J Ck L) (ρ : Ck) (a : ZQ K) :
    evZ R ρ a = ∑ i ∈ Finset.range (a.natDegree + 1), R.vx (a.coeff i) * algebraMap Ck L ρ ^ i := by
  rw [evZ_apply, eval₂_eq_sum_range, ← CPolynomial.natDegree_toPoly]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CPolynomial.toPoly_coeff, vxHom_apply]; rfl

lemma zLift_monic {μ : Poly K} (hμ : (tp μ).Monic) : (zLift μ).monic := by
  rw [CPolynomial.monic_toPoly_iff, tp_zLift]; exact hμ.map _

lemma evZ_zLift_root (R : AlgRealK J Ck L) {ρ : Ck} {μ : Poly K} (hρ : cvalK ρ μ = 0) :
    evZ R ρ (zLift μ) = 0 := by
  rw [evZ_zLift, hρ, map_zero]

/-- At a root of `μ`, reduction modulo `μ` is invisible. -/
lemma evZ_modByMonic (R : AlgRealK J Ck L) {ρ : Ck} {μ : Poly K} (hμ : (tp μ).Monic) (hρ : cvalK ρ μ = 0)
    (a : ZQ K) : evZ R ρ (a.modByMonic (zLift μ)) = evZ R ρ a := by
  have hm := zLift_monic hμ
  have h := Polynomial.modByMonic_add_div (tp a) (tp (zLift μ))
  conv_rhs => rw [evZ_apply, ← h]
  rw [evZ_apply, CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ hm, eval₂_add, eval₂_mul,
    ← evZ_apply R ρ (zLift μ), evZ_zLift_root R hρ, zero_mul, add_zero]

omit [IsAlgClosed Ck] in
lemma cval_of_mem_rootsZ {μ : Poly K} (hμ : μ ≠ 0) {ρ : Ck} (h : ρ ∈ rootsZK Ck μ) : cvalK ρ μ = 0 := by
  classical
  have hμ' : tp μ ≠ 0 := fun h0 => hμ (CPolynomial.toPoly_injective (by rw [h0, CPolynomial.toPoly_zero]))
  unfold rootsZK at h
  rw [Multiset.mem_toFinset, mem_roots_map_of_injective (algebraMap K Ck).injective hμ'] at h
  exact h

/-- **The root sum is the trace** (`μ` monic and separable). -/
lemma sum_evZ (R : AlgRealK J Ck L) {μ : Poly K} (hμ : (tp μ).Monic) (hsep : (tp μ).Separable) (a : ZQ K) :
    ∑ ρ ∈ rootsZK Ck μ, evZ R ρ a = R.vx (trQ μ a) := by
  classical
  have hμ0 : μ ≠ 0 := fun h0 => hμ.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  have hnq : (tp μ).natDegree = μ.natDegree := (CPolynomial.natDegree_toPoly _).symm
  set d := μ.natDegree with hd
  set r := a.modByMonic (zLift μ) with hr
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
    have he : rootsZK Ck μ = ∅ := by
      simp [rootsZK, h1]
    rw [he, Finset.sum_empty, trQ, ← hd, hd0]
    simp [AlgRealK.vx]
  have hpt : ∀ ρ ∈ rootsZK Ck μ, evZ R ρ a =
      ∑ i ∈ Finset.range d, R.vx (r.coeff i) * algebraMap Ck L ρ ^ i := by
    intro ρ hρ
    rw [← evZ_modByMonic R hμ (cval_of_mem_rootsZ hμ0 hρ) a, ← hr, evZ_apply,
      eval₂_eq_sum_range' _ hlt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CPolynomial.toPoly_coeff, vxHom_apply]; rfl
  have hnodup := nodup_roots (hsep.map (f := algebraMap K Ck))
  have hRq0 : tp μ ≠ 0 := hμ.ne_zero
  have hpow : ∀ i < d, ∑ ρ ∈ rootsZK Ck μ, algebraMap Ck L ρ ^ i =
      algebraMap K L ((Risch.GK.Run.powerSumsC μ).getD i 0) := by
    intro i hi
    have hps := Risch.GK.Run.powerSumsQ_spec (C := Ck) (tp μ) hRq0 i (by rw [hnq]; exact hi)
    rw [rootsZK, Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hnodup.dedup,
      Risch.GK.Run.powerSumsC_eq, IsScalarTower.algebraMap_apply K Ck L, hps, Risch.Run.mpsum,
      map_multiset_sum, Multiset.map_map]
    simp
  rw [Finset.sum_congr rfl hpt, Finset.sum_comm, trQ, ← vxHom_vx, map_list_sum, List.map_map,
    Risch.GC.list_sum_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_sum, hpow i (Finset.mem_range.1 hi)]
  simp only [Function.comp_apply, map_mul, vxHom_vx, ← hr]
  rw [show R.vx (pCK ((Risch.GK.Run.powerSumsC μ).getD i 0)) =
      algebraMap K L ((Risch.GK.Run.powerSumsC μ).getD i 0) by
    simp [AlgRealK.vx, pCK, CPolynomial.C_toPoly]]
  ring

end Risch.GK.M2
