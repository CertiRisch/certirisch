import Risch.AlgC.M2.RB.RemNorm
import Risch.GK.M2.RB.RemEval

/-!
# ADR 0065 GK group 4 (over a field `K`): M2-S18's `z`-norm lemmas

Ported from `Risch/AlgC/M2/RB/RemNorm.lean` (ADR 0065 §28.49, route R): `yVal` and the `z`-norm lemmas class C's
completeness proof uses (`natDegree_mod_zLift_lt`, `evZ_eq_sum_lt`, `zMat_row`, `zInv_mul`, `card_rootsZ`,
`zMat_det_ne`), over `AlgRealK` with constants `Ck` a `K`-algebra; same proofs (`cval`, `rootsZ` as `cvalK`,
`rootsZK`). The `y`-norm lemmas on `superM1` curves (`CurveB`, `Curve` sections) are not in the run's closure and are
not ported. The ℚ file is unchanged.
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

/-- `Σₖ Xₖ(x, ρ)·yᵏ`. -/
noncomputable def yVal (R : AlgRealK J Ck L) (ρ : Ck) {n : ℕ} (X : Fin n → ZQ K) : L :=
  ∑ k : Fin n, evZ R ρ (X k) * R.y ^ (k : ℕ)

section Z

variable (R : AlgRealK J Ck L)

lemma natDegree_mod_zLift_lt {μ : Poly K} (hμ : (tp μ).Monic) (hd : 0 < μ.natDegree) (a : ZQ K) :
    (tp (a.modByMonic (zLift μ))).natDegree < μ.natDegree := by
  have hnq : (tp μ).natDegree = μ.natDegree := (CPolynomial.natDegree_toPoly _).symm
  have hm := zLift_monic hμ
  rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ hm, tp_zLift]
  have hq1 : tp (zLift μ) ≠ 1 := fun h1 => by
    have := congrArg natDegree h1
    rw [tp_zLift, hμ.natDegree_map, natDegree_one] at this
    omega
  rw [tp_zLift] at hq1
  have := natDegree_modByMonic_lt (tp a) (hμ.map pCHom) hq1
  rwa [hμ.natDegree_map, hnq] at this

lemma evZ_eq_sum_lt (ρ : Ck) (a : ZQ K) {d : ℕ} (h : (tp a).natDegree < d) :
    evZ R ρ a = ∑ i : Fin d, R.vx (a.coeff i) * algebraMap Ck L ρ ^ (i : ℕ) := by
  rw [evZ_apply, eval₂_eq_sum_range' _ h,
    ← Fin.sum_univ_eq_sum_range (fun i => (vxHom R) ((tp a).coeff i) * algebraMap Ck L ρ ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CPolynomial.toPoly_coeff, vxHom_vx]

/-- `zMat`'s row identity at a root: `Σᵢ ρⁱ·Zᵢⱼ = ρʲ·N(ρ)`. -/
lemma zMat_row {μ : Poly K} (hμ : (tp μ).Monic) (hd : 0 < μ.natDegree) {ρ : Ck} (hρ : cvalK ρ μ = 0)
    (N : ZQ K) (j : Fin μ.natDegree) :
    ∑ i : Fin μ.natDegree, algebraMap Ck L ρ ^ (i : ℕ) * R.vx (zMat μ N i j) =
      algebraMap Ck L ρ ^ (j : ℕ) * evZ R ρ N := by
  have h : algebraMap Ck L ρ ^ (j : ℕ) * evZ R ρ N =
      evZ R ρ ((CPolynomial.X ^ (j : ℕ) * N).modByMonic (zLift μ)) := by
    rw [evZ_modByMonic R hμ hρ, map_mul, map_pow, evZ_X]
  rw [h, evZ_eq_sum_lt R ρ _ (natDegree_mod_zLift_lt hμ hd _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zMat, mul_comm]

/-- **`S·N = Q` at a root** (`Z·adj Z = det Z`). -/
lemma zInv_mul {μ : Poly K} (hμ : (tp μ).Monic) (hd : 0 < μ.natDegree) {ρ : Ck} (hρ : cvalK ρ μ = 0)
    (N : ZQ K) : evZ R ρ (zInv μ N hd) * evZ R ρ N = R.vx (zMat μ N).det := by
  set Z := zMat μ N
  have hS : evZ R ρ (zInv μ N hd) = ∑ i : Fin μ.natDegree, R.vx (Z.adjugate i ⟨0, hd⟩) *
      algebraMap Ck L ρ ^ (i : ℕ) := by
    rw [zInv, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, evZ_C, evZ_X]
  rw [hS, Finset.sum_mul]
  have h1 : ∀ i : Fin μ.natDegree, R.vx (Z.adjugate i ⟨0, hd⟩) * algebraMap Ck L ρ ^ (i : ℕ) *
      evZ R ρ N = ∑ k : Fin μ.natDegree, algebraMap Ck L ρ ^ (k : ℕ) *
        (R.vx (Z k i) * R.vx (Z.adjugate i ⟨0, hd⟩)) := fun i => by
    rw [mul_assoc, ← zMat_row R hμ hd hρ N i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  have h2 : ∀ k : Fin μ.natDegree, ∑ i : Fin μ.natDegree, algebraMap Ck L ρ ^ (k : ℕ) *
      (R.vx (Z k i) * R.vx (Z.adjugate i ⟨0, hd⟩)) =
        algebraMap Ck L ρ ^ (k : ℕ) * R.vx ((Z * Z.adjugate) k ⟨0, hd⟩) := fun k => by
    rw [← Finset.mul_sum, Matrix.mul_apply, ← vxHom_vx, map_sum]
    simp only [map_mul, vxHom_vx]
  rw [Finset.sum_congr rfl fun k _ => h2 k, Matrix.mul_adjugate, Finset.sum_eq_single ⟨0, hd⟩]
  · simp [Matrix.one_apply]
  · intro k _ hk
    simp [Matrix.one_apply, hk, AlgRealK.vx]
  · simp

lemma card_rootsZ {μ : Poly K} (hsep : (tp μ).Separable) :
    (rootsZK Ck μ).card = μ.natDegree := by
  classical
  have hnodup := nodup_roots (hsep.map (f := algebraMap K Ck))
  rw [rootsZK, Multiset.toFinset_card_of_nodup hnodup,
    splits_iff_card_roots.1 (IsAlgClosed.splits _), natDegree_map, CPolynomial.natDegree_toPoly]

/-- **`Q ≠ 0`** when `N(ρ) ≠ 0` at every root (Vandermonde over the distinct roots). -/
lemma zMat_det_ne {μ : Poly K} (hμ : (tp μ).Monic) (hsep : (tp μ).Separable) (hd : 0 < μ.natDegree)
    (N : ZQ K) (hN : ∀ ρ ∈ rootsZK Ck μ, evZ R ρ N ≠ 0) : R.vx (zMat μ N).det ≠ 0 := by
  classical
  have hμ0 : μ ≠ 0 := fun h0 => hμ.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  have hcard := card_rootsZ (Ck := Ck) hsep
  set e := (rootsZK Ck μ).equivFin
  set f : Fin μ.natDegree → Ck := fun r => (e.symm (Fin.cast hcard.symm r) : Ck)
  have hfmem : ∀ r, f r ∈ rootsZK Ck μ := fun r => (e.symm (Fin.cast hcard.symm r)).2
  have hfinj : Function.Injective f := fun a b h => by
    have := e.symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ this
  set V := Matrix.vandermonde (fun r => algebraMap Ck L (f r))
  set Zv := (vxHom R).mapMatrix (zMat μ N)
  have hVZ : V * Zv = Matrix.diagonal (fun r => evZ R (f r) N) * V := by
    ext r j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, Zv, Matrix.vandermonde_apply, RingHom.mapMatrix_apply, Matrix.map_apply, vxHom_vx]
    rw [zMat_row R hμ hd (cval_of_mem_rootsZ hμ0 (hfmem r)) N j, mul_comm]
  have hV : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact (algebraMap Ck L).injective.comp hfinj
  have h := congrArg Matrix.det hVZ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (∏ r, _)] at h
  have hZ : Zv.det = ∏ r, evZ R (f r) N := mul_left_cancel₀ hV h
  rw [← vxHom_vx, RingHom.map_det, hZ]
  exact Finset.prod_ne_zero_iff.2 fun r _ => hN _ (hfmem r)

end Z

end Risch.GK.M2
