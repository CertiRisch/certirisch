import Risch.AlgC.M2.RB.RemEval
import Risch.AlgC.M1.LinIff
import Risch.AlgC.M1.P2
import Risch.GCInt.Lin

/-!
# ADR 0058 part B, B4: M2-S18's norm lemmas

* the `y`-norm: `X(ρ)·X̃(ρ) = N(ρ)` (`row_mulMatG`, `M·adj M = det M`), and `N(ρ) ≠ 0` when
  `X(ρ) ≠ 0` (a kernel vector over `Ck(x)` would contradict the independence of `1, y, …, y^{n−1}`,
  `GReal.bL_indep`);
* the derivative: `(nT)·X(ρ)′ = Σₖ (yDer X)ₖ(ρ)·yᵏ` (`n·T·y′ = T′·y`);
* the `z`-norm: `S(ρ)·N(ρ) = Q` at every root (`zMat`'s row identity, `Z·adj Z = det Z`), and `Q ≠ 0`
  when every `N(ρ) ≠ 0` (Vandermonde over the `deg μ` distinct roots).
-/

namespace Risch.AlgC.M2

open Risch Risch.GC Risch.GCInt Risch.G5 CompPoly Risch.AlgC.M1 Polynomial
open scoped Differential

set_option linter.unusedSectionVars false

local notation "tp" => CPolynomial.toPoly

variable {J : AlgInput} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `Σₖ Xₖ(x, ρ)·yᵏ`. -/
noncomputable def yVal (R : AlgReal J Ck L) (ρ : Ck) {n : ℕ} (X : Fin n → ZQ) : L :=
  ∑ k : Fin n, evZ R ρ (X k) * R.y ^ (k : ℕ)

/-- Products through the multiplication matrix. -/
lemma row_mulVec {A : Type*} [CommRing A] (n : ℕ) (F y : A) (hy : y ^ n = F) (b w : Fin n → A) :
    ∑ i : Fin n, y ^ (i : ℕ) * (mulMatG n F b).mulVec w i =
      (∑ k : Fin n, b k * y ^ (k : ℕ)) * ∑ j : Fin n, w j * y ^ (j : ℕ) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := row_mulMatG n F y hy b j
  calc ∑ i : Fin n, y ^ (i : ℕ) * (mulMatG n F b i j * w j)
      = (∑ i : Fin n, y ^ (i : ℕ) * mulMatG n F b i j) * w j := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = _ := by
        rw [h]; simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring

lemma evZ_mapMatrix_mulMatG (R : AlgReal J Ck L) (ρ : Ck) {n : ℕ} (T : PQ) (X : Fin n → ZQ) :
    (evZ R ρ).mapMatrix (mulMatG n (CPolynomial.C T) X) =
      mulMatG n (R.vx T) (fun k => evZ R ρ (X k)) := by
  rw [map_mulMatG, evZ_C]

section CurveB

variable {T : PQ} (hS : SupBase J.C) (hT : superF J.C = some T)
include hS hT

lemma y_pow_vx_B (R : AlgReal J Ck L) : R.y ^ J.C.n = R.vx T := by
  have h := (R.toGE hS.eis).y_pow (inp := gin J) hT
  rw [tCk, ← (R.toGE hS.eis).vx_eq_ψ T] at h
  exact h

/-- **The `y`-norm identity:** `X(ρ)·X̃(ρ) = N(ρ)`. -/
lemma yNorm_mul_B (R : AlgReal J Ck L) (ρ : Ck) (hn : 0 < J.C.n) (X : Fin J.C.n → ZQ) :
    yVal R ρ X * yVal R ρ (fun i => (mulMatG J.C.n (CPolynomial.C T) X).adjugate i ⟨0, hn⟩) =
      evZ R ρ (mulMatG J.C.n (CPolynomial.C T) X).det := by
  set M := mulMatG J.C.n (CPolynomial.C T) X with hM
  set M' := (evZ R ρ).mapMatrix M with hM'
  have hM'eq : M' = mulMatG J.C.n (R.vx T) (fun k => evZ R ρ (X k)) := evZ_mapMatrix_mulMatG R ρ T X
  have hadj : ∀ i, evZ R ρ (M.adjugate i ⟨0, hn⟩) = M'.adjugate i ⟨0, hn⟩ := fun i => by
    show (evZ R ρ).mapMatrix M.adjugate i ⟨0, hn⟩ = _
    rw [RingHom.map_adjugate]
  have hdet : evZ R ρ M.det = M'.det := by rw [hM', RingHom.map_det]
  have hmv : M'.mulVec (fun i => M'.adjugate i ⟨0, hn⟩) =
      fun i => if i = ⟨0, hn⟩ then M'.det else 0 := by
    funext i
    have h2 := congrFun (congrFun (Matrix.mul_adjugate M') i) ⟨0, hn⟩
    rw [Matrix.mul_apply] at h2
    rw [Matrix.mulVec, dotProduct, h2, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hrow := row_mulVec J.C.n (R.vx T) R.y (y_pow_vx_B hS hT R) (fun k => evZ R ρ (X k))
    (fun i => M'.adjugate i ⟨0, hn⟩)
  rw [← hM'eq, hmv] at hrow
  rw [yVal, yVal]
  simp only [hadj]
  rw [← hrow, hdet, Finset.sum_eq_single ⟨0, hn⟩]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

/-- Values of `ℚ[x][z]` at `z = ρ` lie in `Ck(x)`. -/
lemma evZ_mem_B (R : AlgReal J Ck L) (ρ : Ck) (a : ZQ) : evZ R ρ a ∈ (R.toGE hS.eis).Kx := by
  rw [evZ_eq_sum]
  refine IntermediateField.sum_mem _ fun i _ => IntermediateField.mul_mem _ ?_ ?_
  · exact (R.toGE hS.eis).vx_mem (a.coeff i)
  · exact pow_mem (IntermediateField.algebraMap_mem (R.toGE hS.eis).Kx ρ) i

/-- **The `y`-norm is nonzero** where `X(ρ)` is: a kernel vector over `Ck(x)` would give
`X(ρ)·Σ vⱼ yʲ = 0` with `1, y, …, y^{n−1}` independent over `Ck(x)`. -/
lemma yNorm_ne_B (R : AlgReal J Ck L) (ρ : Ck) (X : Fin J.C.n → ZQ) (hX : yVal R ρ X ≠ 0) :
    evZ R ρ (mulMatG J.C.n (CPolynomial.C T) X).det ≠ 0 := by
  have : Fact (Irreducible (gin J).C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (hS.eis)⟩
  set G := R.toGE hS.eis
  set M := mulMatG J.C.n (CPolynomial.C T) X with hM
  let M' : Matrix (Fin J.C.n) (Fin J.C.n) G.Kx := fun i j => ⟨evZ R ρ (M i j), evZ_mem_B hS hT R ρ _⟩
  have hmap : (algebraMap G.Kx L).mapMatrix M' = (evZ R ρ).mapMatrix M := rfl
  intro h0
  have hdet : M'.det = 0 := by
    apply (algebraMap G.Kx L).injective
    rw [RingHom.map_det, hmap, ← RingHom.map_det, h0, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hrow := row_mulVec J.C.n (R.vx T) R.y (y_pow_vx_B hS hT R) (fun k => evZ R ρ (X k))
    (fun j => algebraMap G.Kx L (v j))
  have hmv : (mulMatG J.C.n (R.vx T) (fun k => evZ R ρ (X k))).mulVec
      (fun j => algebraMap G.Kx L (v j)) = 0 := by
    rw [← evZ_mapMatrix_mulMatG, ← hmap]
    funext i
    have h1 := congrArg (algebraMap G.Kx L) (congrFun hv i)
    simpa [Matrix.mulVec, dotProduct, map_sum] using h1
  rw [hmv] at hrow
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hrow
  have hsum : ∑ j : Fin J.C.n, algebraMap G.Kx L (v j) * R.y ^ (j : ℕ) = 0 :=
    (mul_eq_zero.1 hrow.symm).resolve_left hX
  have hind := G.bL_indep (checkC01_basis (hS.mc))
  have hz := (Fintype.linearIndependent_iff.1 hind) v (by
    rw [← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show G.bL (powB J.C.n) (j : ℕ) = R.y ^ (j : ℕ) from G.bL_powB (j : ℕ) j.2, Algebra.smul_def])
  exact hv0 (funext hz)

/-- `n·T·(yᵏ)′ = k·T′·yᵏ`. -/
lemma nT_pow_deriv_B (R : AlgReal J Ck L) (k : ℕ) :
    R.vx (pC (J.C.n : ℚ) * T) * (R.y ^ k)′ = (k : L) * R.vx (CPolynomial.derivative T) * R.y ^ k := by
  have hn : 1 ≤ J.C.n := by have := two_le_n_of_superF hT; omega
  have hyn := y_pow_vx_B hS hT R
  have hd : (J.C.n : L) * R.y ^ (J.C.n - 1) * R.y′ = R.vx (CPolynomial.derivative T) := by
    rw [← vx_derivative_E hS.eis R, ← hyn, Derivation.leibniz_pow]; simp [smul_eq_mul]; ring
  have hvx : R.vx (pC (J.C.n : ℚ) * T) = (J.C.n : L) * R.vx T := by
    rw [← vxHom_apply, map_mul, vxHom_apply, vxHom_apply]
    simp [AlgReal.vx, pC, CPolynomial.C_toPoly]
  rw [hvx, Derivation.leibniz_pow, ← hd, ← hyn]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have e1 : R.y ^ J.C.n = R.y ^ (J.C.n - 1) * R.y := by rw [← pow_succ]; congr 1; omega
    have e2 : R.y ^ k = R.y ^ (k - 1) * R.y := by rw [← pow_succ]; congr 1; omega
    simp only [smul_eq_mul, nsmul_eq_mul]
    rw [e1, e2]; ring

/-- **The derivative:** `(nT)·X(ρ)′ = Σₖ (yDer X)ₖ(ρ)·yᵏ`. -/
lemma yDer_val_B (R : AlgReal J Ck L) (ρ : Ck) (X : Fin J.C.n → ZQ) :
    R.vx (pC (J.C.n : ℚ) * T) * (yVal R ρ X)′ = yVal R ρ (yDer J.C.n T X) := by
  rw [yVal, yVal, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, yDer, map_add, map_mul, map_mul, evZ_C, evZ_C,
    evZ_dxZ_E hS.eis, mul_add, add_mul]
  have h := nT_pow_deriv_B hS hT R k
  have hk : R.vx (pC (k : ℚ) * CPolynomial.derivative T) = (k : L) * R.vx (CPolynomial.derivative T) := by
    rw [← vxHom_apply, map_mul, vxHom_apply, vxHom_apply]
    simp [AlgReal.vx, pC, CPolynomial.C_toPoly]
  rw [hk]
  linear_combination (evZ R ρ (X k)) * h


end CurveB

section Curve

variable {T : PQ} (hS : superM1 J.C = true) (hT : superF J.C = some T)
include hS hT

lemma y_pow_vx (R : AlgReal J Ck L) : R.y ^ J.C.n = R.vx T :=
  y_pow_vx_B (supBase_of_superM1 hS) hT R

/-- **The `y`-norm identity:** `X(ρ)·X̃(ρ) = N(ρ)`. -/
lemma yNorm_mul (R : AlgReal J Ck L) (ρ : Ck) (hn : 0 < J.C.n) (X : Fin J.C.n → ZQ) :
    yVal R ρ X * yVal R ρ (fun i => (mulMatG J.C.n (CPolynomial.C T) X).adjugate i ⟨0, hn⟩) =
      evZ R ρ (mulMatG J.C.n (CPolynomial.C T) X).det :=
  yNorm_mul_B (supBase_of_superM1 hS) hT R ρ hn X

/-- Values of `ℚ[x][z]` at `z = ρ` lie in `Ck(x)`. -/
lemma evZ_mem (R : AlgReal J Ck L) (ρ : Ck) (a : ZQ) : evZ R ρ a ∈ (R.toG hS).Kx :=
  evZ_mem_B (supBase_of_superM1 hS) hT R ρ a

/-- **The `y`-norm is nonzero** where `X(ρ)` is: a kernel vector over `Ck(x)` would give
`X(ρ)·Σ vⱼ yʲ = 0` with `1, y, …, y^{n−1}` independent over `Ck(x)`. -/
lemma yNorm_ne (R : AlgReal J Ck L) (ρ : Ck) (X : Fin J.C.n → ZQ) (hX : yVal R ρ X ≠ 0) :
    evZ R ρ (mulMatG J.C.n (CPolynomial.C T) X).det ≠ 0 :=
  yNorm_ne_B (supBase_of_superM1 hS) hT R ρ X hX

/-- `n·T·(yᵏ)′ = k·T′·yᵏ`. -/
lemma nT_pow_deriv (R : AlgReal J Ck L) (k : ℕ) :
    R.vx (pC (J.C.n : ℚ) * T) * (R.y ^ k)′ = (k : L) * R.vx (CPolynomial.derivative T) * R.y ^ k :=
  nT_pow_deriv_B (supBase_of_superM1 hS) hT R k

/-- **The derivative:** `(nT)·X(ρ)′ = Σₖ (yDer X)ₖ(ρ)·yᵏ`. -/
lemma yDer_val (R : AlgReal J Ck L) (ρ : Ck) (X : Fin J.C.n → ZQ) :
    R.vx (pC (J.C.n : ℚ) * T) * (yVal R ρ X)′ = yVal R ρ (yDer J.C.n T X) :=
  yDer_val_B (supBase_of_superM1 hS) hT R ρ X

end Curve

/-! ### The `z`-norm -/

section Z

variable (R : AlgReal J Ck L)

lemma natDegree_mod_zLift_lt {μ : PQ} (hμ : (tp μ).Monic) (hd : 0 < μ.natDegree) (a : ZQ) :
    (tp (a.modByMonic (zLift μ))).natDegree < μ.natDegree := by
  have hnq : (tp μ).natDegree = μ.natDegree := (CPolynomial.natDegree_toPoly _).symm
  rw [CPolynomial.modByMonic_toPoly_eq_modByMonic _ _ (zLift_monic hμ), tp_zLift]
  have hq1 : (tp μ).map pCHom ≠ 1 := fun h1 => by
    have := congrArg natDegree h1
    rw [hμ.natDegree_map, natDegree_one] at this
    omega
  have := natDegree_modByMonic_lt (tp a) (hμ.map pCHom) hq1
  rwa [hμ.natDegree_map, hnq] at this

lemma evZ_eq_sum_lt (ρ : Ck) (a : ZQ) {d : ℕ} (h : (tp a).natDegree < d) :
    evZ R ρ a = ∑ i : Fin d, R.vx (a.coeff i) * algebraMap Ck L ρ ^ (i : ℕ) := by
  rw [evZ_apply, eval₂_eq_sum_range' _ h,
    ← Fin.sum_univ_eq_sum_range (fun i => (vxHom R) ((tp a).coeff i) * algebraMap Ck L ρ ^ i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CPolynomial.toPoly_coeff, vxHom_apply]

/-- `zMat`'s row identity at a root: `Σᵢ ρⁱ·Zᵢⱼ = ρʲ·N(ρ)`. -/
lemma zMat_row {μ : PQ} (hμ : (tp μ).Monic) (hd : 0 < μ.natDegree) {ρ : Ck} (hρ : cval ρ μ = 0)
    (N : ZQ) (j : Fin μ.natDegree) :
    ∑ i : Fin μ.natDegree, algebraMap Ck L ρ ^ (i : ℕ) * R.vx (zMat μ N i j) =
      algebraMap Ck L ρ ^ (j : ℕ) * evZ R ρ N := by
  have h : algebraMap Ck L ρ ^ (j : ℕ) * evZ R ρ N =
      evZ R ρ ((CPolynomial.X ^ (j : ℕ) * N).modByMonic (zLift μ)) := by
    rw [evZ_modByMonic R hμ hρ, map_mul, map_pow, evZ_X]
  rw [h, evZ_eq_sum_lt R ρ _ (natDegree_mod_zLift_lt hμ hd _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [zMat, mul_comm]

/-- **`S·N = Q` at a root** (`Z·adj Z = det Z`). -/
lemma zInv_mul {μ : PQ} (hμ : (tp μ).Monic) (hd : 0 < μ.natDegree) {ρ : Ck} (hρ : cval ρ μ = 0)
    (N : ZQ) : evZ R ρ (zInv μ N hd) * evZ R ρ N = R.vx (zMat μ N).det := by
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
    rw [← Finset.mul_sum, Matrix.mul_apply, ← vxHom_apply, map_sum]
    simp only [map_mul, vxHom_apply]
  rw [Finset.sum_congr rfl fun k _ => h2 k, Matrix.mul_adjugate, Finset.sum_eq_single ⟨0, hd⟩]
  · simp [Matrix.one_apply]
  · intro k _ hk
    simp [Matrix.one_apply, hk, AlgReal.vx]
  · simp

lemma card_rootsZ {μ : PQ} (hsep : (tp μ).Separable) :
    (rootsZ Ck μ).card = μ.natDegree := by
  classical
  have hnodup := nodup_roots (hsep.map (f := algebraMap ℚ Ck))
  rw [rootsZ, Multiset.toFinset_card_of_nodup hnodup,
    splits_iff_card_roots.1 (IsAlgClosed.splits _), natDegree_map, CPolynomial.natDegree_toPoly]

/-- **`Q ≠ 0`** when `N(ρ) ≠ 0` at every root (Vandermonde over the distinct roots). -/
lemma zMat_det_ne {μ : PQ} (hμ : (tp μ).Monic) (hsep : (tp μ).Separable) (hd : 0 < μ.natDegree)
    (N : ZQ) (hN : ∀ ρ ∈ rootsZ Ck μ, evZ R ρ N ≠ 0) : R.vx (zMat μ N).det ≠ 0 := by
  classical
  have hμ0 : μ ≠ 0 := fun h0 => hμ.ne_zero (by rw [h0, CPolynomial.toPoly_zero])
  have hcard := card_rootsZ (Ck := Ck) hsep
  set e := (rootsZ Ck μ).equivFin
  set f : Fin μ.natDegree → Ck := fun r => (e.symm (Fin.cast hcard.symm r) : Ck)
  have hfmem : ∀ r, f r ∈ rootsZ Ck μ := fun r => (e.symm (Fin.cast hcard.symm r)).2
  have hfinj : Function.Injective f := fun a b h => by
    have := e.symm.injective (Subtype.ext h)
    exact Fin.cast_injective _ this
  set V := Matrix.vandermonde (fun r => algebraMap Ck L (f r))
  set Zv := (vxHom R).mapMatrix (zMat μ N)
  have hVZ : V * Zv = Matrix.diagonal (fun r => evZ R (f r) N) * V := by
    ext r j
    rw [Matrix.mul_apply, Matrix.diagonal_mul]
    simp only [V, Zv, Matrix.vandermonde_apply, RingHom.mapMatrix_apply, Matrix.map_apply, vxHom_apply]
    rw [zMat_row R hμ hd (cval_of_mem_rootsZ hμ0 (hfmem r)) N j, mul_comm]
  have hV : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde_ne_zero_iff]
    exact (algebraMap Ck L).injective.comp hfinj
  have h := congrArg Matrix.det hVZ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm (∏ r, _)] at h
  have hZ : Zv.det = ∏ r, evZ R (f r) N := mul_left_cancel₀ hV h
  rw [← vxHom_apply, RingHom.map_det, hZ]
  exact Finset.prod_ne_zero_iff.2 fun r _ => hN _ (hfmem r)

end Z

end Risch.AlgC.M2
