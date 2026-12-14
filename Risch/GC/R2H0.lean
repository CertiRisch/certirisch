import Risch.GC.R2Trager
import Risch.GC.R2HOne

/-!
# C1 T9: `h = 1` (ADR 0065 §11.4 T9, Lemma C2′ item 1 of §10.3)

The producer's coordinates at infinity are the coordinates in the local basis `Bi` of `φ(eltVal e)` in
`FF C.atInf` (`phiInf_eltVal_coords`).
-/

namespace Risch.GC.R2

open CompPoly Polynomial Risch.GC.K Risch.Diag
open scoped Matrix

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

local notation "tp" => CPolynomial.toPoly

section Lead

open HahnSeries

/-- `a(1/t)` as a Laurent series: `Σ_d a_d·t^{−d}`. -/
lemma LS_sig (a : Polynomial K) :
    LS (sigK (algebraMap (Polynomial K) (RatFunc K) a)) =
      ∑ d ∈ Finset.range (a.natDegree + 1), single (-(d : ℤ)) (a.coeff d) := by
  rw [show sigK (algebraMap (Polynomial K) (RatFunc K) a) = sigG (algebraMap (Polynomial K) (RatFunc K) a) from rfl,
    sigG_alg, aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, map_inv₀, LS_X, inv_pow, ← zpow_natCast, ← zpow_neg, single_one_zpow,
    show LS (algebraMap K (RatFunc K) (a.coeff d)) = HahnSeries.C (a.coeff d) from by
      rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← lsP_eq]; simp [lsP],
    HahnSeries.C_apply, single_mul_single, zero_add, mul_one]

lemma coeff_LS_sig_mul (a : Polynomial K) (x : LaurentSeries K) (m : ℤ) :
    (LS (sigK (algebraMap (Polynomial K) (RatFunc K) a)) * x).coeff m =
      ∑ d ∈ Finset.range (a.natDegree + 1), a.coeff d * x.coeff (m + d) := by
  rw [LS_sig, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_single_mul, sub_neg_eq_add]

/-- **The leading-coefficient bound** (Lemma C2's degree equivalence): rows `R i` with no coefficients below `k i`
and a nonsingular matrix of the coefficients at `k i`; if `Σᵢ aᵢ(1/t)·R i j` has no pole for every `j`, then
`deg aᵢ ≤ k i` for every nonzero `aᵢ`. -/
theorem lead_bound {n : ℕ} (R : Fin n → Fin n → LaurentSeries K) (k : Fin n → ℤ)
    (hLB : ∀ i j, LB (k i) (R i j))
    (hN : (Matrix.of fun i j => (R i j).coeff (k i)).det ≠ 0)
    (a : Fin n → Polynomial K)
    (h0 : ∀ j, LB 0 (∑ i, LS (sigK (algebraMap (Polynomial K) (RatFunc K) (a i))) * R i j)) :
    ∀ i, a i ≠ 0 → ((a i).natDegree : ℤ) ≤ k i := by
  classical
  by_contra hc
  push_neg at hc
  obtain ⟨i1, hi1, hlt⟩ := hc
  set S := Finset.univ.filter fun i => a i ≠ 0
  have hS : S.Nonempty := ⟨i1, by simp [S, hi1]⟩
  set f : Fin n → ℤ := fun i => k i - (a i).natDegree
  set m := S.inf' hS f
  have hm : m < 0 := lt_of_le_of_lt (Finset.inf'_le (s := S) f (b := i1) (by simp [S, hi1]))
    (show f i1 < 0 by simp only [f]; omega)
  have hmle : ∀ i, a i ≠ 0 → m ≤ k i - (a i).natDegree := fun i hi => Finset.inf'_le f (by simp [S, hi])
  set lam : Fin n → K := fun i => if a i ≠ 0 ∧ k i - (a i).natDegree = m then (a i).leadingCoeff else 0
  have hcoef : ∀ j, (∑ i, LS (sigK (algebraMap (Polynomial K) (RatFunc K) (a i))) * R i j).coeff m =
      ∑ i, lam i * (R i j).coeff (k i) := by
    intro j
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_LS_sig_mul]
    by_cases ha : a i = 0
    · simp [lam, ha]
    have hmi := hmle i ha
    rw [Finset.sum_eq_single (a i).natDegree]
    · by_cases heq : k i - (a i).natDegree = m
      · simp only [lam, ha, heq, ne_eq, not_false_eq_true, and_self, if_true, Polynomial.leadingCoeff]
        congr 2; omega
      · have : m + (a i).natDegree < k i := by omega
        simp only [lam, ha, heq, ne_eq, not_false_eq_true, true_and, if_false, zero_mul]
        rw [hLB i j _ this, mul_zero]
    · intro d hd hne
      have hd' : d < (a i).natDegree := by
        have := Finset.mem_range.1 hd; omega
      rw [hLB i j _ (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) h
  have hvec : Matrix.vecMul lam (Matrix.of fun i j => (R i j).coeff (k i)) = 0 := by
    funext j
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply]
    simp only [Matrix.of_apply]
    rw [← hcoef j]
    exact h0 j m hm
  have hlam := Matrix.eq_zero_of_vecMul_eq_zero hN hvec
  obtain ⟨i2, hi2S, hi2⟩ := Finset.exists_mem_eq_inf' hS f
  have hi2a : a i2 ≠ 0 := by simpa [S] using hi2S
  have : lam i2 = 0 := congrFun hlam i2
  have heq : k i2 - (a i2).natDegree = m := by simp only [m, hi2, f]
  simp only [lam, hi2a, ne_eq, not_false_eq_true, true_and, heq, if_true] at this
  exact hi2a (Polynomial.leadingCoeff_eq_zero.1 this)

/-- The converse: `deg aᵢ ≤ k i` gives no pole. -/
theorem lead_bound_conv {n : ℕ} (R : Fin n → Fin n → LaurentSeries K) (k : Fin n → ℤ)
    (hLB : ∀ i j, LB (k i) (R i j)) (a : Fin n → Polynomial K)
    (hdeg : ∀ i, a i ≠ 0 → ((a i).natDegree : ℤ) ≤ k i) (j : Fin n) :
    LB 0 (∑ i, LS (sigK (algebraMap (Polynomial K) (RatFunc K) (a i))) * R i j) := by
  intro m hm
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_LS_sig_mul]
  by_cases ha : a i = 0
  · simp [ha]
  refine Finset.sum_eq_zero fun d hd => ?_
  have := Finset.mem_range.1 hd
  have h1 := hdeg i ha
  rw [hLB i j _ (by omega), mul_zero]

end Lead

section Sem

variable (C : Curve K)

/-- `φ(eltVal e) = Σ_r uv(e, r)·wʳ`. -/
lemma phiInf_eltVal (e : Elt K) :
    AC.phiInf C (eltVal C e) =
      ∑ r ∈ Finset.range C.n, algebraMap (RatFunc K) (FF C.atInf) (uv C.infExp e r) * yF C.atInf ^ r := by
  rw [eltVal, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, map_pow, AC.phiInf_of, AC.phiInf_y, AC.tInvE, mul_pow, ← mul_assoc, ← map_pow,
    ← AdjoinRoot.algebraMap_eq, ← map_mul, uv, zpow_neg, zpow_natCast, inv_pow, ← pow_mul]

/-- The numerator matrix of `Bi` over `K(t)`. -/
noncomputable def NM (Bi : OrderBasis K) : Matrix (Fin C.n) (Fin C.n) (RatFunc K) := (ofL (numMat Bi C.n) C.n C.n).map κ

lemma NM_apply (Bi : OrderBasis K) (i j : Fin C.n) : NM C Bi i j = κ (lget (Bi.num.getD j []) i) := by
  simp [NM, ofL, numMat, mget, lget, List.getD_eq_getElem?_getD]

/-- **Coordinates in the local basis:** `Σ_r u_r·wʳ = Σ_j κ(den_j)·(N⁻¹u)_j·Bi_j`. -/
lemma sum_w_eq (Bi : OrderBasis K) (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0)
    (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0) (u : ℕ → RatFunc K) :
    ∑ r ∈ Finset.range C.n, algebraMap (RatFunc K) (FF C.atInf) (u r) * yF C.atInf ^ r =
      ∑ j : Fin C.n, algebraMap (RatFunc K) (FF C.atInf)
        (κ (lget Bi.den j) * (((NM C Bi)⁻¹) *ᵥ (fun r : Fin C.n => u r)) j) * Bi.elemR C.atInf j := by
  set M := NM C Bi
  set v := M⁻¹ *ᵥ (fun r : Fin C.n => u r)
  have hdetM : M.det ≠ 0 := by
    rw [show M = κ.mapMatrix (ofL (numMat Bi C.n) C.n C.n) from rfl, ← RingHom.map_det]
    exact κ_ne_zero hdet
  have hMv : M *ᵥ v = fun r : Fin C.n => u r := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdetM), Matrix.one_mulVec]
  have hj : ∀ j : Fin C.n, algebraMap (RatFunc K) (FF C.atInf) (κ (lget Bi.den j) * v j) * Bi.elemR C.atInf j =
      ∑ i : Fin C.n, algebraMap (RatFunc K) (FF C.atInf) (M i j * v j) * yF C.atInf ^ (i : ℕ) := by
    intro j
    have hd : κ (lget Bi.den j) ≠ 0 := κ_ne_zero (hden j)
    unfold OrderBasis.elemR
    rw [← Fin.sum_univ_eq_sum_range (fun i => algebraMap (RatFunc K) (FF C.atInf)
      (algebraMap (Polynomial K) (RatFunc K) (tp (lget (Bi.num.getD j []) i))) * yF C.atInf ^ i) C.atInf.n,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show M i j = κ (lget (Bi.num.getD j []) i) from NM_apply C Bi i j, κ_apply, κ_apply]
    rw [κ_apply] at hd
    set φ := algebraMap (RatFunc K) (FF C.atInf)
    calc φ (algebraMap (Polynomial K) (RatFunc K) (tp (lget Bi.den j)) * v j) *
          (φ (algebraMap (Polynomial K) (RatFunc K) (tp (lget (Bi.num.getD j []) i))) * yF C.atInf ^ (i : ℕ) *
            φ (algebraMap (Polynomial K) (RatFunc K) (tp (lget Bi.den j)))⁻¹)
        = φ (algebraMap (Polynomial K) (RatFunc K) (tp (lget Bi.den j)) *
            (algebraMap (Polynomial K) (RatFunc K) (tp (lget Bi.den j)))⁻¹ *
            (algebraMap (Polynomial K) (RatFunc K) (tp (lget (Bi.num.getD j []) i)) * v j)) * yF C.atInf ^ (i : ℕ) := by
          simp only [map_mul]; ring
      _ = _ := by rw [mul_inv_cancel₀ hd, one_mul]
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm,
    ← Fin.sum_univ_eq_sum_range (fun r => algebraMap (RatFunc K) (FF C.atInf) (u r) * yF C.atInf ^ r) C.n]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  congr 2
  have := congrFun hMv i
  simp only [Matrix.mulVec, dotProduct] at this
  exact this.symm

end Sem

section Coords

variable (C : Curve K)

/-- **The producer's coordinates at infinity are the coordinates of `φ(eltVal e)` in `Bi`.** -/
theorem phiInf_eltVal_coords (Bi : OrderBasis K) (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0)
    (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0) (e : Elt K) (he : e.2 ≠ 0) :
    AC.phiInf C (eltVal C e) = ∑ j : Fin C.n, algebraMap (RatFunc K) (FF C.atInf)
      (rv ((locCoords (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n e).getD j ⟨0, 1, 0⟩)) * Bi.elemR C.atInf j := by
  rw [phiInf_eltVal, sum_w_eq C Bi hdet hden]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rv_locCoords Bi C.infExp C.n e hdet he j]
  rfl

end Coords

/-! ## The local membership at `t = 0` and the subalgebra `H⁰` -/

section Loc

lemma LB_LS_poly (q : Polynomial K) : LB 0 (LS (algebraMap (Polynomial K) (RatFunc K) q)) := by
  intro m hm
  rw [← lsP_eq, lsP_coeff, if_pos hm]

variable (C : Curve K) (Bi : OrderBasis K)

/-- `z ∈ FF C.atInf` has coordinates in `Bi` with no pole at `t = 0`. -/
def LocIn (z : FF C.atInf) : Prop :=
  ∃ c : Fin C.atInf.n → RatFunc K,
    z = ∑ j, algebraMap (RatFunc K) (FF C.atInf) (c j) * Bi.elemR C.atInf j ∧ ∀ j, LB 0 (LS (c j))

variable {C Bi}

lemma locIn_add {z z' : FF C.atInf} (hz : LocIn C Bi z) (hz' : LocIn C Bi z') : LocIn C Bi (z + z') := by
  obtain ⟨c, rfl, hc⟩ := hz
  obtain ⟨c', rfl, hc'⟩ := hz'
  refine ⟨c + c', ?_, fun j => by rw [Pi.add_apply, map_add]; exact LB_add (hc j) (hc' j)⟩
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, map_add, add_mul]

lemma locIn_smul {r : RatFunc K} (hr : LB 0 (LS r)) {z : FF C.atInf} (hz : LocIn C Bi z) :
    LocIn C Bi (algebraMap (RatFunc K) (FF C.atInf) r * z) := by
  obtain ⟨c, rfl, hc⟩ := hz
  refine ⟨fun j => r * c j, ?_, fun j => by
    rw [map_mul]; have := LB_mul hr (hc j); simpa using this⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]

lemma locIn_mul (m : Fin C.atInf.n → Fin C.atInf.n → Fin C.atInf.n → Polynomial K)
    (hm : ∀ i j, Bi.elemR C.atInf i * Bi.elemR C.atInf j =
      ∑ k, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K) (m i j k)) * Bi.elemR C.atInf k)
    {z z' : FF C.atInf} (hz : LocIn C Bi z) (hz' : LocIn C Bi z') : LocIn C Bi (z * z') := by
  obtain ⟨c, rfl, hc⟩ := hz
  obtain ⟨c', rfl, hc'⟩ := hz'
  refine ⟨fun k => ∑ i, ∑ j, c i * c' j * algebraMap (Polynomial K) (RatFunc K) (m i j k), ?_, fun k => ?_⟩
  · rw [Finset.sum_mul_sum]
    have : ∀ i j, algebraMap (RatFunc K) (FF C.atInf) (c i) * Bi.elemR C.atInf i *
        (algebraMap (RatFunc K) (FF C.atInf) (c' j) * Bi.elemR C.atInf j) =
        ∑ k, algebraMap (RatFunc K) (FF C.atInf) (c i * c' j * algebraMap (Polynomial K) (RatFunc K) (m i j k)) *
          Bi.elemR C.atInf k := by
      intro i j
      rw [show algebraMap (RatFunc K) (FF C.atInf) (c i) * Bi.elemR C.atInf i *
        (algebraMap (RatFunc K) (FF C.atInf) (c' j) * Bi.elemR C.atInf j) =
        algebraMap (RatFunc K) (FF C.atInf) (c i * c' j) * (Bi.elemR C.atInf i * Bi.elemR C.atInf j) by
          rw [map_mul]; ring, hm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, ← map_mul]
    simp only [this, map_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  · rw [map_sum]
    refine LB_sum _ _ fun i _ => ?_
    rw [map_sum]
    refine LB_sum _ _ fun j _ => ?_
    rw [map_mul, map_mul]
    have := LB_mul (LB_mul (hc i) (hc' j)) (LB_LS_poly (m i j k))
    simpa using this

end Loc

section H0

variable (C : Curve K) (Bi : OrderBasis K) (m : Fin C.atInf.n → Fin C.atInf.n → Fin C.atInf.n → Polynomial K)
  (hm : ∀ i j, Bi.elemR C.atInf i * Bi.elemR C.atInf j =
    ∑ k, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K) (m i j k)) * Bi.elemR C.atInf k)
  (o : Fin C.atInf.n → Polynomial K)
  (ho : (1 : FF C.atInf) = ∑ j, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K) (o j)) *
    Bi.elemR C.atInf j)

include ho in
lemma locIn_one : LocIn C Bi 1 :=
  ⟨fun j => algebraMap (Polynomial K) (RatFunc K) (o j), ho, fun j => LB_LS_poly (o j)⟩

lemma phiInf_algebraMap_K (a : K) :
    AC.phiInf C (algebraMap K (FF C) a) =
      algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K) (Polynomial.C a)) := by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K) (FF C), AC.phiInf_of, sigK_const,
    IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K), Polynomial.algebraMap_eq]

/-- **`H⁰`**: the elements of `FF C` integral over `K[x]` (no affine pole) whose image at infinity has
coordinates in `Bi` with no pole at `t = 0`. -/
noncomputable def H0 : Subalgebra K (FF C) where
  carrier := {x | IsIntegral (Polynomial K) x ∧ LocIn C Bi (AC.phiInf C x)}
  mul_mem' := fun {x y} hx hy => ⟨hx.1.mul hy.1, by rw [map_mul]; exact locIn_mul m hm hx.2 hy.2⟩
  add_mem' := fun {x y} hx hy => ⟨hx.1.add hy.1, by rw [map_add]; exact locIn_add hx.2 hy.2⟩
  algebraMap_mem' := fun a => ⟨by
      rw [IsScalarTower.algebraMap_apply K (Polynomial K) (FF C)]; exact isIntegral_algebraMap, by
      rw [phiInf_algebraMap_K, ← mul_one (algebraMap (RatFunc K) (FF C.atInf) _)]
      exact locIn_smul (LB_LS_poly _) (locIn_one C Bi o ho)⟩

end H0

section Charac

variable (C : Curve K) (Bi : OrderBasis K)

/-- The coordinate of `φ(Σᵢ aᵢ·Wᵢ)` at `Bi_j`. -/
noncomputable def combCoord (W : List (Elt K)) (a : Fin C.n → Polynomial K) (j : Fin C.n) : RatFunc K :=
  ∑ i, sigK (algebraMap (Polynomial K) (RatFunc K) (a i)) *
    rv ((locCoords (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n (W.getD i ([], 1))).getD j ⟨0, 1, 0⟩)

lemma smul_eq_alg (a : Polynomial K) (v : FF C) :
    a • v = algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) a) * v := by
  rw [Algebra.smul_def, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C)]

theorem phi_comb (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (W : List (Elt K)) (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0) (a : Fin C.n → Polynomial K) :
    AC.phiInf C (∑ i, a i • eltVal C (W.getD i ([], 1))) =
      ∑ j : Fin C.atInf.n, algebraMap (RatFunc K) (FF C.atInf) (combCoord C Bi W a j) * Bi.elemR C.atInf j := by
  rw [map_sum]
  have hi : ∀ i : Fin C.n, AC.phiInf C (a i • eltVal C (W.getD i ([], 1))) =
      ∑ j : Fin C.atInf.n, algebraMap (RatFunc K) (FF C.atInf)
        (sigK (algebraMap (Polynomial K) (RatFunc K) (a i)) *
          rv ((locCoords (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n (W.getD i ([], 1))).getD j ⟨0, 1, 0⟩)) *
        Bi.elemR C.atInf j := by
    intro i
    rw [smul_eq_alg, map_mul, AC.phiInf_of, phiInf_eltVal_coords C Bi hdet hden _ (hd i), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← map_sum]
  rfl

end Charac

section Charac2

variable (C : Curve K) (Bi : OrderBasis K) (m : Fin C.atInf.n → Fin C.atInf.n → Fin C.atInf.n → Polynomial K)
  (hm : ∀ i j, Bi.elemR C.atInf i * Bi.elemR C.atInf j =
    ∑ k, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K) (m i j k)) * Bi.elemR C.atInf k)
  (o : Fin C.atInf.n → Polynomial K)
  (ho : (1 : FF C.atInf) = ∑ j, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K) (o j)) *
    Bi.elemR C.atInf j)

lemma LS_combCoord (W : List (Elt K)) (a : Fin C.n → Polynomial K) (j : Fin C.n) :
    LS (combCoord C Bi W a j) =
      ∑ i, LS (sigK (algebraMap (Polynomial K) (RatFunc K) (a i))) * RM Bi C.infExp C.n W i j := by
  rw [combCoord, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, RM, TF.ls_eq_rv]

/-- **`H⁰` in Trager's basis:** `x ∈ H⁰` iff `x = Σᵢ aᵢ·Wᵢ` with `deg aᵢ ≤ kᵢ`. -/
theorem mem_H0_iff (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (W : List (Elt K)) (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0)
    (hspan : ∀ x : FF C, IsIntegral (Polynomial K) x ↔ x ∈ eltSpan C C.n W)
    (hli : LinearIndependent (RatFunc K) (fun j : Fin C.atInf.n => Bi.elemR C.atInf j))
    (hN : (Matrix.of fun i j : Fin C.n =>
      (RM Bi C.infExp C.n W i j).coeff (kv (Bi := Bi) (E := C.infExp) (n := C.n) W i)).det ≠ 0)
    (x : FF C) :
    x ∈ H0 C Bi m hm o ho ↔ ∃ a : Fin C.n → Polynomial K,
      (∀ i, a i ≠ 0 → ((a i).natDegree : ℤ) ≤ kv (Bi := Bi) (E := C.infExp) (n := C.n) W i) ∧
      x = ∑ i, a i • eltVal C (W.getD i ([], 1)) := by
  constructor
  · rintro ⟨hint, c, hc, hcLB⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (Polynomial K)).1 ((hspan x).1 hint)
    refine ⟨a, ?_, ha.symm⟩
    have hφ := phi_comb C Bi hdet hden W hd a
    rw [ha, hc] at hφ
    have hdiff : ∑ j : Fin C.atInf.n, (c j - combCoord C Bi W a j) • Bi.elemR C.atInf j = 0 := by
      simp only [Algebra.smul_def, map_sub, sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 hφ
    have hcc : ∀ j : Fin C.atInf.n, combCoord C Bi W a j = c j := fun j =>
      (sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 hli) _ hdiff j)).symm
    refine lead_bound (fun i j => RM Bi C.infExp C.n W i j)
      (fun i : Fin C.n => kv (Bi := Bi) (E := C.infExp) (n := C.n) W i)
      (RM_LB hdet W hd) hN a fun j => ?_
    have e := LS_combCoord C Bi W a j
    rw [← e, hcc j]
    exact hcLB j
  · rintro ⟨a, hdeg, rfl⟩
    refine ⟨(hspan _).2 (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, rfl⟩)), combCoord C Bi W a, phi_comb C Bi hdet hden W hd a, fun j => ?_⟩
    have e := LS_combCoord C Bi W a j
    rw [e]
    exact lead_bound_conv (fun i j => RM Bi C.infExp C.n W i j) _ (RM_LB hdet W hd) a hdeg j

end Charac2

section Dim

variable (C : Curve K) (Bi : OrderBasis K)

/-- **Trager's basis is `K[x]`-linearly independent** (its matrix at infinity is nonsingular). -/
theorem comb_eq_zero (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (W : List (Elt K)) (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0)
    (hli : LinearIndependent (RatFunc K) (fun j : Fin C.atInf.n => Bi.elemR C.atInf j))
    (hRM : (RM Bi C.infExp C.n W).det ≠ 0) (a : Fin C.n → Polynomial K)
    (h : ∑ i, a i • eltVal C (W.getD i ([], 1)) = 0) : ∀ i, a i = 0 := by
  have hφ := phi_comb C Bi hdet hden W hd a
  rw [h, map_zero] at hφ
  have h0 : ∑ j : Fin C.atInf.n, combCoord C Bi W a j • Bi.elemR C.atInf j = 0 := by
    simp only [Algebra.smul_def]; exact hφ.symm
  have hc : ∀ j : Fin C.atInf.n, combCoord C Bi W a j = 0 := (Fintype.linearIndependent_iff.1 hli) _ h0
  have hv : Matrix.vecMul (fun i => LS (sigK (algebraMap (Polynomial K) (RatFunc K) (a i)))) (RM Bi C.infExp C.n W) = 0 := by
    funext j
    have e := LS_combCoord C Bi W a j
    rw [hc j, map_zero] at e
    rw [Matrix.vecMul, dotProduct, Pi.zero_apply, e]
  have hz := Matrix.eq_zero_of_vecMul_eq_zero hRM hv
  intro i
  have h1 : LS (sigK (algebraMap (Polynomial K) (RatFunc K) (a i))) = 0 := congrFun hz i
  have h2 : sigK (algebraMap (Polynomial K) (RatFunc K) (a i)) = 0 :=
    (LS : RatFunc K →+* LaurentSeries K).injective (by rw [h1, map_zero])
  have h3 : algebraMap (Polynomial K) (RatFunc K) (a i) = 0 := by
    have := congrArg sigK h2; rwa [sigK_sigK, map_zero] at this
  exact (IsFractionRing.injective (Polynomial K) (RatFunc K)) (by rw [h3, map_zero])

lemma deg_iff_degreeLT (a : Polynomial K) (k : ℤ) :
    (a ≠ 0 → (a.natDegree : ℤ) ≤ k) ↔ a ∈ Polynomial.degreeLT K (k + 1).toNat := by
  rw [Polynomial.mem_degreeLT]
  by_cases ha : a = 0
  · simp only [ha, ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_iff, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree ha, Nat.cast_lt]
    constructor
    · intro h; have := h ha; omega
    · intro h _; omega

/-- The degree-bounded coefficients. -/
noncomputable def coefMap (W : List (Elt K)) (mk : Fin C.n → ℕ) :
    ((i : Fin C.n) → Polynomial.degreeLT K (mk i)) →ₗ[K] FF C where
  toFun a := ∑ i, (a i : Polynomial K) • eltVal C (W.getD i ([], 1))
  map_add' a b := by simp only [Pi.add_apply, Submodule.coe_add, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, Submodule.coe_smul, RingHom.id_apply, Finset.smul_sum, smul_assoc]

instance (m : ℕ) : Module.Free K (Polynomial.degreeLT K m) := Module.Free.of_equiv (Polynomial.degreeLTEquiv K m).symm
instance (m : ℕ) : Module.Finite K (Polynomial.degreeLT K m) := Module.Finite.equiv (Polynomial.degreeLTEquiv K m).symm

lemma finrank_degreeLT (m : ℕ) : Module.finrank K (Polynomial.degreeLT K m) = m := by
  rw [(Polynomial.degreeLTEquiv K m).finrank_eq, Module.finrank_fin_fun]

end Dim

section HOne

lemma list_sum_map_fin_nat {α : Type*} (l : List α) (f : α → ℕ) (d : α) {m : ℕ} (hl : l.length = m) :
    (l.map f).sum = ∑ i : Fin m, f (l.getD i d) := by
  subst hl
  conv_lhs => rw [← List.ofFn_getElem (xs := l)]
  rw [List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => by rw [List.getD_eq_getElem _ _ i.2]; rfl

lemma hTerm_neg (k : ℤ) : hTerm (-k) = (k + 1).toNat := by
  unfold hTerm; split_ifs with h <;> omega

variable (C : Curve K) (Bi : OrderBasis K) (m : Fin C.atInf.n → Fin C.atInf.n → Fin C.atInf.n → Polynomial K)
  (hm : ∀ i j, Bi.elemR C.atInf i * Bi.elemR C.atInf j =
    ∑ k, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K) (m i j k)) * Bi.elemR C.atInf k)
  (o : Fin C.atInf.n → Polynomial K)
  (ho : (1 : FF C.atInf) = ∑ j, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K) (o j)) *
    Bi.elemR C.atInf j)

include hm ho in
/-- **`h = 1` (T9, Lemma C2′ item 1):** on an absolutely irreducible input, Trager's normalized basis has
`Σᵢ (kᵢ + 1)⁺ = 1`. `H⁰` is the image of `{(aᵢ) : deg aᵢ ≤ kᵢ}` (`mem_H0_iff`), injectively (`comb_eq_zero`), and a
finite-dimensional `K`-subalgebra of `FF C`, so of dimension 1 (`finrank_subalgebra_eq_one`). -/
theorem hOfK_eq_one (hA : AbsIrr C) (hn2 : 2 ≤ C.n) (hl : C.low.length = C.n) [Nontrivial (FF C)]
    (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (W : List (Elt K)) (hW : W.length = C.n) (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0)
    (hspan : ∀ x : FF C, IsIntegral (Polynomial K) x ↔ x ∈ eltSpan C C.n W)
    (hli : LinearIndependent (RatFunc K) (fun j : Fin C.atInf.n => Bi.elemR C.atInf j))
    (hRM : (RM Bi C.infExp C.n W).det ≠ 0)
    (hN : (Matrix.of fun i j : Fin C.n =>
      (RM Bi C.infExp C.n W i j).coeff (kv (Bi := Bi) (E := C.infExp) (n := C.n) W i)).det ≠ 0) :
    hOfK ((W.map fun e => kRow (locCoords (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n e)).map (·.1)) = 1 := by
  set mk : Fin C.n → ℕ := fun i => (kv (Bi := Bi) (E := C.infExp) (n := C.n) W i + 1).toNat
  set Ψ := coefMap C W mk
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    have := comb_eq_zero C Bi hdet hden W hd hli hRM (fun i => (a i : Polynomial K)) ha
    funext i; exact Subtype.ext (this i)
  have hrange : LinearMap.range Ψ = Subalgebra.toSubmodule (H0 C Bi m hm o ho) := by
    ext x
    rw [LinearMap.mem_range, Subalgebra.mem_toSubmodule, mem_H0_iff C Bi m hm o ho hdet hden W hd hspan hli hN]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun i => (a i : Polynomial K), fun i => (deg_iff_degreeLT _ _).2 (a i).2, rfl⟩
    · rintro ⟨a, hdeg, rfl⟩
      exact ⟨fun i => ⟨a i, (deg_iff_degreeLT _ _).1 (hdeg i)⟩, rfl⟩
  have : FiniteDimensional K (H0 C Bi m hm o ho) := by
    rw [← Subalgebra.finiteDimensional_toSubmodule, ← hrange]
    exact LinearMap.finiteDimensional_range Ψ
  have h1 := finrank_subalgebra_eq_one C hA hn2 hl (H0 C Bi m hm o ho)
  rw [← Subalgebra.finrank_toSubmodule, ← hrange, LinearMap.finrank_range_of_inj hinj,
    Module.finrank_pi_fintype] at h1
  simp only [finrank_degreeLT] at h1
  rw [hOfK_eq, List.map_map, list_sum_map_fin_nat _ _ 0 (m := C.n) (by simp [hW])]
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, hTerm_neg]
  congr 2
  have := kk_getD (Bi := Bi) (E := C.infExp) (n := C.n) W hW i i.2
  rw [List.getD_eq_getElem _ _ (by simp [hW])] at this ⊢
  simpa using this

end HOne

section Base

lemma eltVal_eq_elemR (C : Curve K) (B : OrderBasis K) (j : Fin C.n) (e : Elt K) (h1 : e.1 = B.num.getD j [])
    (h2 : e.2 = lget B.den j) : eltVal C e = B.elemR C j := by
  unfold eltVal OrderBasis.elemR ratOf
  rw [h1, h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [κ_apply, κ_apply, div_eq_mul_inv, map_mul]; ring

lemma eltSpan_eltsOf (C : Curve K) (B : OrderBasis K) : eltSpan C C.n (eltsOf B C.n) = B.spanR C := by
  unfold eltSpan OrderBasis.spanR
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (eltVal_eq_elemR C B i _ (by simp [eltsOf, getD_map_range _ i.2])
      (by simp [eltsOf, getD_map_range _ i.2])).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, eltVal_eq_elemR C B i _ (by simp [eltsOf, getD_map_range _ i.2]) (by simp [eltsOf, getD_map_range _ i.2])⟩

end Base

section Run

open Risch.GC.KR

/-- The run's facts from Trager's normalization on the two Round-2 bases: the normalized basis, its span (the
integral closure), its nonsingular matrices, and `h = 1`. -/
theorem trager_run_facts (C : Curve K) (hA : AbsIrr C) (hn2 : 2 ≤ C.n) (hl : C.low.length = C.n)
    {B : OrderBasis K} {mc : MaxCert K} {p : Poly K} (hB : R2Inv C B p) (hmc : checkMax C B mc = true)
    {Bi : OrderBasis K} {mci : MaxCert K} (hBi : R2InvLoc C.atInf Bi pXK) (hmci : checkMaxAt C.atInf Bi mci = true)
    (tfuel : ℕ) :
    ∃ W kk, trager (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n
        (max tfuel (tragerFuel (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n (eltsOf B C.n))) (eltsOf B C.n) =
          some (W, kk) ∧ hOfK kk = 1 ∧ kk.length = C.n ∧ W.length = C.n ∧ (∀ e ∈ W, e.2 ≠ 0) ∧
      eltSpan C C.n W = B.spanR C ∧ (RM Bi C.infExp C.n W).det ≠ 0 ∧
      (Matrix.of fun i j : Fin C.n =>
        (RM Bi C.infExp C.n W i j).coeff (kv (Bi := Bi) (E := C.infExp) (n := C.n) W i)).det ≠ 0 ∧
      kk = (W.map fun e => kRow (locCoords (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n e)).map (·.1) := by
  haveI : Nontrivial (FF C) := nontrivial_FF C hl (by omega)
  haveI : Nontrivial (FF C.atInf) := nontrivial_FF C.atInf hBi.low (by have := hBi.n2; omega)
  have hdetBi : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0 := hBi.det
  have hdenBi : ∀ j : Fin C.n, lget Bi.den j ≠ 0 := fun j => (hBi.den j j.2).1
  have hW0 : (eltsOf B C.n).length = C.n := eltsOf_length B C.n
  have hd0 : ∀ e ∈ eltsOf B C.n, e.2 ≠ 0 := by
    intro e he
    simp only [eltsOf, List.mem_map, List.mem_range] at he
    obtain ⟨j, hj, rfl⟩ := he
    exact (hB.den j hj).1
  have h0 := det_RM_eltsOf_ne_zero (E := C.infExp) B hB.det (fun j hj => (hB.den j hj).1) hdetBi
    (fun j hj => (hBi.den j hj).1)
  obtain ⟨W, kk, htr, hWl, hWd, hdetRM, hkMat, hkk⟩ :=
    trager_T8 (E := C.infExp) (by omega) hdetBi (eltsOf B C.n) hW0 hd0 h0 tfuel
  have hspanW : eltSpan C C.n W = B.spanR C := by
    rw [trager_span C hdetBi _ h0 _ (eltsOf B C.n) W kk hW0 hd0 rfl htr, eltSpan_eltsOf]
  have hspan : ∀ x : FF C, IsIntegral (Polynomial K) x ↔ x ∈ eltSpan C C.n W := fun x => by
    rw [hspanW, span_eq_integralClosure_red C B mc hmc, Subalgebra.mem_toSubmodule, mem_integralClosure_iff]
  have hfI := checkMaxAt_basis hmci
  have hli : LinearIndependent (RatFunc K) (fun j : Fin C.atInf.n => Bi.elemR C.atInf j) := by
    have := (bK hfI).linearIndependent
    rwa [show ⇑(bK hfI) = fun j => Bi.elemR C.atInf j from funext fun j => by rw [bK_apply, bv_eq_elem hfI]] at this
  have hel : ∀ j : Fin C.atInf.n, Bi.elemR C.atInf j = bE C.atInf Bi j := fun j =>
    elem_eq C.atInf Bi j (hfI.order.len j j.2)
  have hm : ∀ i j : Fin C.atInf.n, Bi.elemR C.atInf i * Bi.elemR C.atInf j =
      ∑ k : Fin C.atInf.n, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K)
        (CPolynomial.toPoly (m3 mci i j (k : ℕ)))) * Bi.elemR C.atInf k := by
    intro i j
    rw [hel, hel, hfI.order.mul i i.2 j j.2, ← Fin.sum_univ_eq_sum_range (fun k => algebraMap (Polynomial K) (FF C.atInf)
      (CPolynomial.toPoly (m3 mci i j k)) * bE C.atInf Bi k) C.atInf.n]
    exact Finset.sum_congr rfl fun k _ => by rw [hel, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
  have ho : (1 : FF C.atInf) = ∑ j : Fin C.atInf.n, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K)
      (RatFunc K) (CPolynomial.toPoly (lget mci.one (j : ℕ)))) * Bi.elemR C.atInf j := by
    rw [hfI.order.one, ← Fin.sum_univ_eq_sum_range (fun j => algebraMap (Polynomial K) (FF C.atInf)
      (CPolynomial.toPoly (lget mci.one j)) * bE C.atInf Bi j) C.atInf.n]
    exact Finset.sum_congr rfl fun k _ => by rw [hel, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
  have hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0 := dF_of W hWl hWd
  have hdetRM' : (RM Bi C.infExp C.n W).det ≠ 0 := by rw [hdetRM]; exact h0
  have hN : (Matrix.of fun i j : Fin C.n =>
      (RM Bi C.infExp C.n W i j).coeff (kv (Bi := Bi) (E := C.infExp) (n := C.n) W i)).det ≠ 0 := by
    convert hkMat using 2
    ext i j
    rw [Matrix.of_apply, RM_lead hdetBi W hd hWl i j]
  have h1 := hOfK_eq_one C Bi _ hm _ ho hA hn2 hl hdetBi hdenBi W hWl hd hspan hli hdetRM' hN
  refine ⟨W, kk, htr, by rw [hkk]; exact h1, by rw [hkk]; simp [hWl], hWl, hWd, hspanW, hdetRM', hN, hkk⟩

end Run

section Const0

variable (C : Curve K) (Bi : OrderBasis K) (m : Fin C.atInf.n → Fin C.atInf.n → Fin C.atInf.n → Polynomial K)
  (hm : ∀ i j, Bi.elemR C.atInf i * Bi.elemR C.atInf j =
    ∑ k, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K) (m i j k)) * Bi.elemR C.atInf k)
  (o : Fin C.atInf.n → Polynomial K)
  (ho : (1 : FF C.atInf) = ∑ j, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K) (o j)) *
    Bi.elemR C.atInf j)

include hm ho in
/-- **The `δ = 0` element is a nonzero constant** (`k = 0`: it lies in `H⁰`, which is `K`). -/
theorem const_of_k0 (hA : AbsIrr C) (hn2 : 2 ≤ C.n) (hl : C.low.length = C.n) [Nontrivial (FF C)]
    (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (W : List (Elt K)) (hW : W.length = C.n) (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0)
    (hspan : ∀ x : FF C, IsIntegral (Polynomial K) x ↔ x ∈ eltSpan C C.n W)
    (hli : LinearIndependent (RatFunc K) (fun j : Fin C.atInf.n => Bi.elemR C.atInf j))
    (hRM : (RM Bi C.infExp C.n W).det ≠ 0)
    (hN : (Matrix.of fun i j : Fin C.n =>
      (RM Bi C.infExp C.n W i j).coeff (kv (Bi := Bi) (E := C.infExp) (n := C.n) W i)).det ≠ 0)
    (i0 : Fin C.n) (hk : kv (Bi := Bi) (E := C.infExp) (n := C.n) W i0 = 0) :
    ∃ c : K, c ≠ 0 ∧ eltVal C (W.getD i0 ([], 1)) = algebraMap K (FF C) c := by
  set mk : Fin C.n → ℕ := fun i => (kv (Bi := Bi) (E := C.infExp) (n := C.n) W i + 1).toNat
  have hmem : eltVal C (W.getD i0 ([], 1)) ∈ H0 C Bi m hm o ho := by
    rw [mem_H0_iff C Bi m hm o ho hdet hden W hd hspan hli hN]
    refine ⟨Pi.single i0 1, fun i hi => ?_, ?_⟩
    · by_cases h : i = i0
      · subst h; rw [Pi.single_eq_same, Polynomial.natDegree_one, hk]; rfl
      · exact absurd (Pi.single_eq_of_ne h _) hi
    · rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (by simp),
        Pi.single_eq_same, one_smul]
  -- `H⁰` is finite-dimensional (the image of the degree-bounded coefficients)
  set Ψ := coefMap C W mk
  have hrange : LinearMap.range Ψ = Subalgebra.toSubmodule (H0 C Bi m hm o ho) := by
    ext x
    rw [LinearMap.mem_range, Subalgebra.mem_toSubmodule, mem_H0_iff C Bi m hm o ho hdet hden W hd hspan hli hN]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨fun i => (a i : Polynomial K), fun i => (deg_iff_degreeLT _ _).2 (a i).2, rfl⟩
    · rintro ⟨a, hdeg, rfl⟩
      exact ⟨fun i => ⟨a i, (deg_iff_degreeLT _ _).1 (hdeg i)⟩, rfl⟩
  have : FiniteDimensional K (H0 C Bi m hm o ho) := by
    rw [← Subalgebra.finiteDimensional_toSubmodule, ← hrange]
    exact LinearMap.finiteDimensional_range Ψ
  have hint : IsIntegral K (⟨_, hmem⟩ : H0 C Bi m hm o ho) := IsIntegral.of_finite K _
  have hint' : IsIntegral K (eltVal C (W.getD i0 ([], 1))) := by
    have := hint.map (H0 C Bi m hm o ho).val
    simpa using this
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (const_of_integral C hA hn2 hl _ hint')
  refine ⟨c, fun h0 => ?_, hc.symm⟩
  rw [h0, map_zero] at hc
  have := comb_eq_zero C Bi hdet hden W hd hli hRM (Pi.single i0 1) (by
    rw [Finset.sum_eq_single i0 (fun i _ hi => by rw [Pi.single_eq_of_ne hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, ← hc])
  have h1 := this i0
  rw [Pi.single_eq_same] at h1
  exact one_ne_zero h1

end Const0

section Lengths

lemma length_ladd (u v : List (Poly K)) : (ladd u v).length = max u.length v.length := by simp [ladd]

lemma eltComb_len (es : List (Elt K)) (coefs : List (Poly K)) (n : ℕ) (h : ∀ e ∈ es, e.1.length ≤ n) :
    (eltComb es coefs n).1.length ≤ n := by
  unfold eltComb eltNorm
  simp only [List.length_map]
  have : ∀ (l : List ℕ) (acc : List (Poly K)), acc.length ≤ n →
      (l.foldl (fun acc i => ladd acc (lscale (lget coefs i * ((es.foldl (fun acc e => acc * e.2) 1) / (es.getD i ([], 1)).2))
        (es.getD i ([], 1)).1)) acc).length ≤ n := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons i l ih =>
      intro acc hacc
      refine ih _ ?_
      rw [length_ladd, lscale, List.length_map]
      refine max_le hacc ?_
      by_cases hi : i < es.length
      · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]; simp
  exact this _ _ (by simp)

theorem trager_len (Si : Solver K) (Bi : OrderBasis K) (E n : ℕ) :
    ∀ (f : ℕ) (W W' : List (Elt K)) (kk : List ℤ), (∀ e ∈ W, e.1.length ≤ n) → trager Si Bi E n f W = some (W', kk) →
      ∀ e ∈ W', e.1.length ≤ n := by
  intro f
  induction f with
  | zero => intro W W' kk _ h; simp [trager] at h
  | succ f ih =>
    intro W W' kk hW h
    simp only [trager] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hW
    · refine ih _ _ _ ?_ h
      intro e he
      rcases List.mem_or_eq_of_mem_set he with h1 | h1
      · exact hW e h1
      · rw [h1]; exact eltComb_len W _ n hW

end Lengths

section W1

/-- The element `1` as `acceptStep` writes it. -/
def unitElt (n : ℕ) : Elt K := ((List.range n).map fun r => if r = 0 then (1 : Poly K) else 0, 1)

lemma eltVal_unit (C : Curve K) (hn : 1 ≤ C.n) : eltVal C (unitElt C.n) = 1 := by
  unfold eltVal unitElt ratOf
  rw [Finset.sum_eq_single 0]
  · simp only [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show 0 < C.n by omega)]
    simp
  · intro r hr hr0
    rw [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hr)]
    simp [hr0]
  · intro h; exact absurd (Finset.mem_range.2 hn) h

lemma orderOf_nodup (n i0 : ℕ) : (orderOf n i0).Nodup := by
  unfold orderOf
  refine List.nodup_cons.2 ⟨fun h => by simp at h, (List.nodup_range).filter _⟩

/-- `acceptStep`'s reordering as a map of `Fin n`. -/
def sig {n i0 : ℕ} (h : i0 < n) (j : Fin n) : Fin n := ⟨(orderOf n i0).getD j 0, (orderOf_getD h j.2).1⟩

lemma sig_injective {n i0 : ℕ} (h : i0 < n) : Function.Injective (sig h) := by
  intro a b hab
  have hl := orderOf_length h
  simp only [sig, Fin.mk.injEq] at hab
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hab
  exact Fin.ext ((orderOf_nodup n i0).getElem_inj_iff.1 hab)

/-- The reordering as an equivalence. -/
noncomputable def sigE {n i0 : ℕ} (h : i0 < n) : Fin n ≃ Fin n :=
  Equiv.ofBijective (sig h) (Finite.injective_iff_bijective.1 (sig_injective h))

lemma sig_eq_i0 {n i0 : ℕ} (h : i0 < n) (j : Fin n) : (sig h j : ℕ) = i0 ↔ (j : ℕ) = 0 := by
  constructor
  · intro hj; by_contra h0; exact (orderOf_getD h j.2).2.2 h0 hj
  · intro h0; exact (orderOf_getD h j.2).2.1 h0

lemma W1Of_getD {n i0 : ℕ} (h : i0 < n) (W : List (Elt K)) (j : Fin n) :
    (W1Of n i0 W).getD j ([], 1) = if (sig h j : ℕ) = i0 then unitElt n else W.getD (sig h j) ([], 1) := by
  have hl := orderOf_length h
  show _ = (if ((orderOf n i0).getD j 0) = i0 then unitElt n else W.getD ((orderOf n i0).getD j 0) ([], 1))
  unfold W1Of
  rw [List.getD_eq_getElem _ _ (by simp [hl]), List.getElem_map, List.getD_eq_getElem (orderOf n i0) 0 (by omega)]
  rfl

variable (C : Curve K)

lemma W1_val {i0 : ℕ} (h : i0 < C.n) (W : List (Elt K)) (j : Fin C.n) :
    eltVal C ((W1Of C.n i0 W).getD j ([], 1)) =
      if (sig h j : ℕ) = i0 then 1 else eltVal C (W.getD (sig h j) ([], 1)) := by
  rw [W1Of_getD h]
  split_ifs
  · exact eltVal_unit C (by omega)
  · rfl

/-- **`W1` spans what `W` spans**, `W_{i0}` being a nonzero constant. -/
theorem eltSpan_W1 {i0 : ℕ} (h : i0 < C.n) (W : List (Elt K)) {c : K} (hc0 : c ≠ 0)
    (hc : eltVal C (W.getD i0 ([], 1)) = algebraMap K (FF C) c) :
    eltSpan C C.n (W1Of C.n i0 W) = eltSpan C C.n W := by
  unfold eltSpan
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    dsimp only
    rw [W1_val C h]
    split_ifs with hj
    · have : (1 : FF C) = Polynomial.C c⁻¹ • eltVal C (W.getD (⟨i0, h⟩ : Fin C.n) ([], 1)) := by
        rw [show ((⟨i0, h⟩ : Fin C.n) : ℕ) = i0 from rfl, hc, Algebra.smul_def,
          IsScalarTower.algebraMap_apply K (Polynomial K) (FF C), Polynomial.algebraMap_eq,
          ← map_mul, ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, map_one]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i0, h⟩, rfl⟩)
    · exact Submodule.subset_span ⟨sig h j, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨j, rfl⟩ := (sigE h).surjective i
    have hj := W1_val C h W j
    change eltVal C (W.getD (sig h j) ([], 1)) ∈ _
    by_cases hj0 : (sig h j : ℕ) = i0
    · have : eltVal C (W.getD (sig h j) ([], 1)) = Polynomial.C c • eltVal C ((W1Of C.n i0 W).getD j ([], 1)) := by
        rw [hj, if_pos hj0, hj0, hc, Algebra.smul_def, mul_one,
          IsScalarTower.algebraMap_apply K (Polynomial K) (FF C), Polynomial.algebraMap_eq]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · have : eltVal C (W.getD (sig h j) ([], 1)) = eltVal C ((W1Of C.n i0 W).getD j ([], 1)) := by
        rw [hj, if_neg hj0]
      rw [this]
      exact Submodule.subset_span ⟨j, rfl⟩

end W1

section DiscRel

/-- **The discriminants of two bases, one inside the other's span**: `disc B' = det(P)²·disc B`. (The relation in
`discDeg_mono`'s proof.) -/
theorem discOf_rel {C : Curve K} {B B' : OrderBasis K} (hc : R2Core C B) (hc' : R2Core C B')
    (hsub : ∀ j : Fin C.n, B'.elemR C j ∈ B.spanR C) :
    ∃ P : Matrix (Fin C.n) (Fin C.n) (Polynomial K), tp (discOf C B') = P.det ^ 2 * tp (discOf C B) := by
  haveI := KR.nontrivial_FF C hc.low (by have := hc.n2; omega)
  have hF : KR.BasisFacts C B (c1Of C B 1) := basisFacts_c1 (bridgeCore hc)
  have hF' : KR.BasisFacts C B' (c1Of C B' 1) := basisFacts_c1 (bridgeCore hc')
  have hP : ∀ r : Fin C.n, ∃ P : Fin C.n → Polynomial K, ∑ j, P j • B.elemR C j = B'.elemR C r := fun r =>
    (Submodule.mem_span_range_iff_exists_fun (Polynomial K)).1 (hsub r)
  choose P hPr using hP
  set Pm : Matrix (Fin C.n) (Fin C.n) (Polynomial K) := Matrix.of P
  refine ⟨Pm, ?_⟩
  have hold : (KR.bK hF' : Fin C.n → FF C) =
      ((Pm.map (algebraMap (Polynomial K) (RatFunc K))).map (algebraMap (RatFunc K) (FF C))).mulVec (KR.bK hF) := by
    funext r
    rw [KR.bK_apply, KR.bv_eq_elem hF', ← hPr r, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [KR.bK_apply, KR.bv_eq_elem hF, Matrix.map_apply, Matrix.map_apply, ← IsScalarTower.algebraMap_apply,
      Algebra.smul_def]
    rfl
  have := discr_old_eq (KR.bK hF) (Pm.map (algebraMap (Polynomial K) (RatFunc K))) (KR.bK hF') hold
  rw [KR.discr_bK hF, KR.discr_bK hF',
    show (Pm.map (algebraMap (Polynomial K) (RatFunc K))).det = algebraMap (Polynomial K) (RatFunc K) Pm.det from
      (RingHom.map_det (algebraMap (Polynomial K) (RatFunc K)) Pm).symm, ← map_pow, ← map_mul] at this
  have hinj := IsFractionRing.injective (Polynomial K) (RatFunc K)
  rw [discOf, discOf, TOf_eq' (p := 1), TOf_eq' (p := 1)]
  exact hinj this

/-- With both inclusions, `det P` is a unit: the two discriminants differ by a nonzero constant square. -/
theorem discOf_same_span {C : Curve K} {B B' : OrderBasis K} (hc : R2Core C B) (hc' : R2Core C B')
    (hsub : ∀ j : Fin C.n, B'.elemR C j ∈ B.spanR C) (hsub' : ∀ j : Fin C.n, B.elemR C j ∈ B'.spanR C)
    (h0 : discOf C B ≠ 0) :
    discOf C B' ≠ 0 ∧ ∀ m : ℕ, ∀ q : Polynomial K, tp (discOf C B) ∣ q ^ m → tp (discOf C B') ∣ q ^ m := by
  obtain ⟨P, hP⟩ := discOf_rel hc hc' hsub
  obtain ⟨Q, hQ⟩ := discOf_rel hc' hc hsub'
  have h0' : tp (discOf C B) ≠ 0 := fun h => h0 (CPolynomial.toPoly_injective (by rw [h, CPolynomial.toPoly_zero]))
  have hB' : tp (discOf C B') ≠ 0 := fun h => h0' (by rw [hQ, h, mul_zero])
  refine ⟨fun h => hB' (by rw [h, CPolynomial.toPoly_zero]), fun m q hd => ?_⟩
  have hPQ : tp (discOf C B') = P.det ^ 2 * (Q.det ^ 2 * tp (discOf C B')) := by
    conv_lhs => rw [hP]
    rw [hQ]
  have e : tp (discOf C B') * ((P.det * Q.det) ^ 2 - 1) = 0 := by linear_combination (-1 : Polynomial K) * hPQ
  have hu : P.det ^ 2 * Q.det ^ 2 = 1 := by
    rw [← mul_pow]; exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left hB')
  have hPu : IsUnit (P.det ^ 2) := ⟨⟨P.det ^ 2, Q.det ^ 2, hu, by rw [mul_comm]; exact hu⟩, rfl⟩
  rw [hP]
  exact hPu.mul_left_dvd.2 hd

end DiscRel

section W1Indep

variable (C : Curve K)

lemma W1Of_length {n i0 : ℕ} (h : i0 < n) (W : List (Elt K)) : (W1Of n i0 W).length = n := by
  simp [W1Of, orderOf_length h]

lemma elemR_obOf (es : List (Elt K)) (j : Fin C.n) (hj : (j : ℕ) < es.length) :
    (obOf es).elemR C j = eltVal C (es.getD j ([], 1)) :=
  (eltVal_eq_elemR C (obOf es) j _ (obOf_num es j hj).symm (obOf_den es j hj).symm).symm

lemma spanR_obOf (es : List (Elt K)) (hl : es.length = C.n) : (obOf es).spanR C = eltSpan C C.n es := by
  unfold OrderBasis.spanR eltSpan
  congr 1
  ext x
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩; exact ⟨j, (elemR_obOf C es j (by rw [hl]; exact j.2)).symm⟩
  · rintro ⟨j, rfl⟩; exact ⟨j, elemR_obOf C es j (by rw [hl]; exact j.2)⟩

variable (Bi : OrderBasis K)

/-- **`W1` is `K[x]`-linearly independent** (`W`'s independence through the reordering and the unit). -/
theorem comb_W1_zero (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (W : List (Elt K)) (hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0)
    (hli : LinearIndependent (RatFunc K) (fun j : Fin C.atInf.n => Bi.elemR C.atInf j))
    (hRM : (RM Bi C.infExp C.n W).det ≠ 0) {i0 : ℕ} (h : i0 < C.n) {c : K} (hc0 : c ≠ 0)
    (hc : eltVal C (W.getD i0 ([], 1)) = algebraMap K (FF C) c) (a : Fin C.n → Polynomial K)
    (ha : ∑ j, a j • eltVal C ((W1Of C.n i0 W).getD j ([], 1)) = 0) : ∀ j, a j = 0 := by
  set σ := sigE h
  have hσ : ∀ j, σ j = sig h j := fun _ => rfl
  set b : Fin C.n → Polynomial K := fun i =>
    a (σ.symm i) * (if (i : ℕ) = i0 then Polynomial.C c⁻¹ else 1)
  have hsum : ∑ i, b i • eltVal C (W.getD i ([], 1)) = 0 := by
    rw [← ha, ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hbj : b (σ j) = a j * (if ((sig h j : Fin C.n) : ℕ) = i0 then Polynomial.C c⁻¹ else 1) := by
      show a (σ.symm (σ j)) * _ = _
      rw [Equiv.symm_apply_apply]; rfl
    rw [hbj, W1_val C h W j, hσ]
    split_ifs with hj
    · have hW : eltVal C (W.getD ((sig h j : Fin C.n) : ℕ) ([], 1)) = algebraMap K (FF C) c := by rw [hj, hc]
      rw [hW, mul_smul, Algebra.smul_def (Polynomial.C c⁻¹),
        IsScalarTower.algebraMap_apply K (Polynomial K) (FF C), Polynomial.algebraMap_eq, ← map_mul,
        ← Polynomial.C_mul, inv_mul_cancel₀ hc0, Polynomial.C_1, map_one]
    · rw [mul_one]
  have hb := comb_eq_zero C Bi hdet hden W hd hli hRM b hsum
  intro j
  have := hb (σ j)
  simp only [b, Equiv.symm_apply_apply] at this
  split_ifs at this
  · exact (mul_eq_zero.1 this).resolve_right (by simp [hc0])
  · simpa using this

end W1Indep

section DetIndep

variable (C : Curve K)

/-- **Independence gives a nonsingular numerator matrix.** -/
theorem det_of_indep (es : List (Elt K)) (hl : es.length = C.n) (hden : ∀ j : Fin C.n, (es.getD j ([], 1)).2 ≠ 0)
    (hind : ∀ a : Fin C.n → Polynomial K, ∑ j, a j • eltVal C (es.getD j ([], 1)) = 0 → ∀ j, a j = 0) :
    (ofL (numMat (obOf es) C.n) C.n C.n).det ≠ 0 := by
  set M : Matrix (Fin C.n) (Fin C.n) (Polynomial K) :=
    (CPolynomial.ringEquiv (R := K)).toRingHom.mapMatrix (ofL (numMat (obOf es) C.n) C.n C.n)
  have hMe : ∀ r j : Fin C.n, M r j = tp (lget ((es.getD j ([], 1)).1) r) := by
    intro r j
    simp only [M, RingHom.mapMatrix_apply, Matrix.map_apply, ofL, numMat, Matrix.of_apply, mget, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [← obOf_num es j (by rw [hl]; exact j.2)]
    simp [List.getD_eq_getElem?_getD, lget, r.2, j.2]
  intro h0
  have hM0 : M.det = 0 := by
    rw [show M.det = (CPolynomial.ringEquiv (R := K)).toRingHom (ofL (numMat (obOf es) C.n) C.n C.n).det from
      (RingHom.map_det _ _).symm, h0, map_zero]
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM0
  set a : Fin C.n → Polynomial K := fun j => v j * tp ((es.getD j ([], 1)).2)
  have hsum : ∑ j, a j • eltVal C (es.getD j ([], 1)) = 0 := by
    have hj : ∀ j : Fin C.n, a j • eltVal C (es.getD j ([], 1)) =
        ∑ r : Fin C.n, algebraMap (RatFunc K) (FF C) (algebraMap (Polynomial K) (RatFunc K) (M r j * v j)) * yF C ^ (r : ℕ) := by
      intro j
      have hdj : algebraMap (Polynomial K) (RatFunc K) (tp ((es.getD j ([], 1)).2)) ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (tp_ne_zero (hden j))
      rw [smul_eq_alg, eltVal, ← Fin.sum_univ_eq_sum_range (fun r => algebraMap (RatFunc K) (FF C)
        (ratOf (es.getD j ([], 1)) r) * yF C ^ r) C.n, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← mul_assoc, ← map_mul, hMe, ratOf, κ_apply, κ_apply]
      congr 2
      simp only [a, map_mul]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← Finset.sum_mul, ← map_sum, ← map_sum]
    have := congrFun hv r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [this, map_zero, map_zero, zero_mul]
  have ha := hind a hsum
  apply hv0
  funext j
  have := ha j
  simp only [a] at this
  exact (mul_eq_zero.1 this).resolve_right (tp_ne_zero (hden j))

end DetIndep

section W1Inv

variable (C : Curve K) (Bi : OrderBasis K)

/-- **The re-run's invariant for `W1`**, with maximality. -/
theorem W1_inv {B : OrderBasis K} {mc : MaxCert K} {p : Poly K} (hB : R2Inv C B p) (hmc : checkMax C B mc = true)
    (hdet : (ofL (numMat Bi C.n) C.n C.n).det ≠ 0) (hden : ∀ j : Fin C.n, lget Bi.den j ≠ 0)
    (W : List (Elt K)) (hWl : W.length = C.n) (hWd : ∀ e ∈ W, e.2 ≠ 0) (hWlen : ∀ e ∈ W, e.1.length ≤ C.n)
    (hspanW : eltSpan C C.n W = B.spanR C)
    (hli : LinearIndependent (RatFunc K) (fun j : Fin C.atInf.n => Bi.elemR C.atInf j))
    (hRM : (RM Bi C.infExp C.n W).det ≠ 0) {i0 : ℕ} (h : i0 < C.n) {c : K} (hc0 : c ≠ 0)
    (hc : eltVal C (W.getD i0 ([], 1)) = algebraMap K (FF C) c) :
    R2Inv C (obOf (W1Of C.n i0 W)) p ∧
      ∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ (obOf (W1Of C.n i0 W)).spanR C := by
  have hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0 := dF_of W hWl hWd
  have hl1 := W1Of_length h W
  have hspan1 : (obOf (W1Of C.n i0 W)).spanR C = (integralClosure (Polynomial K) (FF C)).toSubmodule := by
    rw [spanR_obOf C _ hl1, eltSpan_W1 C h W hc0 hc, hspanW, KR.span_eq_integralClosure_red C B mc hmc]
  have hmax : ∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ (obOf (W1Of C.n i0 W)).spanR C := fun x hx => by
    rw [hspan1, Subalgebra.mem_toSubmodule]; exact hx
  have hmemI : ∀ x, x ∈ (obOf (W1Of C.n i0 W)).spanR C ↔ IsIntegral (Polynomial K) x := fun x => by
    rw [hspan1, Subalgebra.mem_toSubmodule, mem_integralClosure_iff]
  have hdenW1 : ∀ j : Fin C.n, ((W1Of C.n i0 W).getD j ([], 1)).2 ≠ 0 := by
    intro j
    rw [W1Of_getD h W j]
    split_ifs
    · exact one_ne_zero
    · exact hd _
  have hlenW1 : ∀ j : Fin C.n, ((W1Of C.n i0 W).getD j ([], 1)).1.length ≤ C.n := by
    intro j
    rw [W1Of_getD h W j]
    split_ifs
    · simp [unitElt]
    · rw [List.getD_eq_getElem _ _ (by rw [hWl]; exact (sig h j).2)]
      exact hWlen _ (List.getElem_mem _)
  have hcoreB := hB.toCore
  have hdet1 := det_of_indep C _ hl1 hdenW1 (comb_W1_zero C Bi hdet hden W hd hli hRM h hc0 hc)
  have hcore1 : R2Core C (obOf (W1Of C.n i0 W)) :=
    { n2 := hB.n2, low := hB.low, numLen := by simp [obOf, hl1], denLen := by simp [obOf, hl1]
      den := fun j hj => ⟨by rw [obOf_den _ j (by rw [hl1]; exact hj)]; exact hdenW1 ⟨j, hj⟩,
        by rw [obOf_num _ j (by rw [hl1]; exact hj)]; exact hlenW1 ⟨j, hj⟩⟩
      det := hdet1
      one := (hmemI 1).2 isIntegral_one
      mul := fun x hx y hy => (hmemI _).2 (((hmemI x).1 hx).mul ((hmemI y).1 hy)) }
  have hsubB : ∀ j : Fin C.n, (obOf (W1Of C.n i0 W)).elemR C j ∈ B.spanR C := fun j => by
    rw [KR.span_eq_integralClosure_red C B mc hmc, Subalgebra.mem_toSubmodule]
    exact (hmemI _).1 (Submodule.subset_span ⟨j, rfl⟩)
  have hsub1 : ∀ j : Fin C.n, B.elemR C j ∈ (obOf (W1Of C.n i0 W)).spanR C := fun j => by
    have : B.elemR C j ∈ B.spanR C := Submodule.subset_span ⟨j, rfl⟩
    rw [KR.span_eq_integralClosure_red C B mc hmc, Subalgebra.mem_toSubmodule] at this
    exact hmax _ this
  obtain ⟨hd0, hdvd⟩ := discOf_same_span hcoreB hcore1 hsubB hsub1 hB.disc0
  obtain ⟨mm, hmm⟩ := hB.discDvd
  have hyB := hB.y
  rw [KR.span_eq_integralClosure_red C B mc hmc, Subalgebra.mem_toSubmodule] at hyB
  exact ⟨⟨hB.n2, hB.low, hcore1.numLen, hcore1.denLen, hcore1.den, hdet1, hB.sqf, hcore1.one, hcore1.mul,
    hmax _ hyB, fun j => (hmemI _).1 (Submodule.subset_span ⟨j, rfl⟩), hd0, ⟨mm, hdvd mm _ hmm⟩⟩, hmax⟩

end W1Inv

section PMax

local notation "A" => Polynomial K

/-- The enlarged order lies in `p⁻¹·Λ`: `p·x ∈ Λ` for `x ∈ Λ''` (`νᵢ = elt(zᵢ)/gᵢ` with `gᵢ ∣ p`). -/
lemma lam2_pmul {C : Curve K} {B : OrderBasis K} {p : Poly K} [Nontrivial (FF C)]
    (hF : KR.BasisFacts C B (c1Of C B p)) (hp : tp p ≠ 0) {x : FF C} (hx : InLam2 C B p x) :
    algebraMap A (FF C) (tp p) * x ∈ KR.ord hF := by
  obtain ⟨y, w, rfl⟩ := hx
  rw [mul_add, Finset.mul_sum]
  refine (KR.ord hF).add_mem ((KR.ord hF).mul_mem ((KR.ord hF).algebraMap_mem _) (KR.elt_mem hF y))
    ((KR.ord hF).sum_mem fun i _ => ?_)
  have hg := g2v_ne (B := B) (p := p) hp i
  have hq : tp p = g2v C B p i * (tp p / g2v C B p i) :=
    (EuclideanDomain.mul_div_cancel' hg (g2v_dvd_p i)).symm
  have e : algebraMap A (FF C) (tp p) * (w i • nu C B p i) =
      algebraMap A (FF C) (w i * (tp p / g2v C B p i)) * KR.elt B C (zcol C B p i) := by
    rw [nu, Algebra.smul_def]
    conv_lhs => rw [hq]
    have e2 : algebraMap A (FF C) (g2v C B p i) * KR.invA C (g2v C B p i) = 1 := KR.mul_invA C hg
    simp only [map_mul]
    linear_combination (algebraMap A (FF C) (tp p / g2v C B p i) * algebraMap A (FF C) (w i) *
      KR.elt B C (zcol C B p i)) * e2
  rw [e]
  exact (KR.ord hF).mul_mem ((KR.ord hF).algebraMap_mem _) (KR.elt_mem hF _)

variable {C : Curve K}

/-- **T6 at `p` only** (local form): a round stops on a basis that is maximal at `p` (an integral `x` with
`p·x ∈ Λ` is in `Λ`). -/
theorem round_stop_of_pmax_loc {B : OrderBasis K} {p : Poly K} (h : R2InvLoc C B p)
    (hmaxp : ∀ x : FF C, IsIntegral A x → algebraMap A (FF C) (tp p) * x ∈ B.spanR C → x ∈ B.spanR C) :
    ∃ c, round C B p = .stop c := by
  rcases hr : round C B p with c | B' | _
  · exact ⟨c, rfl⟩
  · exfalso
    obtain ⟨h', hdrop⟩ := enlarge_loc' h hr
    haveI := KR.nontrivial_FF C h.low (by have := h.n2; omega)
    obtain ⟨-, rfl⟩ := round_enlarge hr
    have hp : tp p ≠ 0 := h.sqf.ne_zero
    have hS : Shape C B := ⟨h.denLen, h.den⟩
    have hcore : R2Core C B := ⟨h.n2, h.low, h.numLen, h.denLen, h.den, h.det, h.one, h.mul⟩
    have hF : KR.BasisFacts C B (c1Of C B p) := basisFacts_c1 (bridgeCore hcore)
    have hsub : ∀ j : Fin C.n, (newBOf C B p).elemR C j ∈ B.spanR C := fun j => by
      refine hmaxp _ (h'.int j) ?_
      rw [← KR.ord_toSubmodule hF, Subalgebra.mem_toSubmodule]
      exact lam2_pmul hF hp (new_sub_lam2 hp hS (Submodule.subset_span ⟨j, rfl⟩))
    have := discDeg_mono h.toCore h'.toCore hsub h'.disc0
    omega
  · exact absurd hr round_ne_stuck

theorem round2_of_pmax_loc {B : OrderBasis K} {p : Poly K} (h : R2InvLoc C B p)
    (hmaxp : ∀ x : FF C, IsIntegral A x → algebraMap A (FF C) (tp p) * x ∈ B.spanR C → x ∈ B.spanR C) (f : ℕ) :
    ∃ c, round2 C p (f + 1) B = some (B, c) ∧ round C B p = .stop c := by
  obtain ⟨c, hc⟩ := round_stop_of_pmax_loc h hmaxp
  exact ⟨c, by rw [round2, hc], hc⟩

end PMax

section AcceptP

/-! The acceptance chain with maximality at `t` only at infinity (`round2_of_pmax_loc`): copies of
`acceptStep_spec`, `TragerFacts`, `decideFrom_spec`, `absIrrDecide_complete_of` (`R2AcceptStep.lean`) with the weaker
hypothesis. -/

theorem acceptStep_spec' [CharZero K] {C : Curve K} {p : Poly K} {fuel fueli : ℕ} {W : List (Elt K)} {δ : List ℤ}
    {i0 : ℕ} (hfind : (List.range C.n).find? (fun i => δ.getD i 0 == 0) = some i0)
    (hfuel : 1 ≤ fuel) (hfueli : 1 ≤ fueli)
    (hpos : ∀ i < C.n, i ≠ i0 → 1 ≤ δ.getD i 0)
    (h1 : R2Inv C (obOf (W1Of C.n i0 W)) p)
    (hmax1 : ∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ (obOf (W1Of C.n i0 W)).spanR C)
    (h2 : R2InvLoc C.atInf (obOf (WinfOf C i0 W δ)) pXK)
    (hmax2 : ∀ x : FF C.atInf, IsIntegral (Polynomial K) x →
      algebraMap (Polynomial K) (FF C.atInf) (tp pXK) * x ∈ (obOf (WinfOf C i0 W δ)).spanR C.atInf →
        x ∈ (obOf (WinfOf C i0 W δ)).spanR C.atInf) :
    ∃ B mc Bi mci δ', acceptStep C p fuel fueli W δ = .accept B mc Bi mci δ' ∧
      AC.checkAccept C B mc Bi mci δ' = true := by
  have hi0 : i0 < C.n := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
  have hδ0 : δ.getD i0 0 = 0 := by
    have := List.find?_some hfind; simpa using this
  obtain ⟨mc, hr1, hs1⟩ := round2_of_max h1 hmax1 (fuel - 1)
  obtain ⟨mci, hr2, hs2⟩ := round2_of_pmax_loc h2 hmax2 (fueli - 1)
  rw [Nat.sub_add_cancel hfuel] at hr1
  rw [Nat.sub_add_cancel hfueli] at hr2
  refine ⟨obOf (W1Of C.n i0 W), mc, obOf (WinfOf C i0 W δ), mci, δ1Of C.n i0 δ,
    by rw [acceptStep_eq C p fuel fueli W δ hfind, hr1]; simp only [hr2], ?_⟩
  have hol := orderOf_length hi0
  have hW1l : (W1Of C.n i0 W).length = C.n := by simp [W1Of, hol]
  have hWil : (WinfOf C i0 W δ).length = C.n := by simp [WinfOf]
  have hδl : (δ1Of C.n i0 δ).length = C.n := by simp [δ1Of, hol]
  have hck := stop_sound' h1.toLoc hs1
  obtain ⟨hw0, hw⟩ := stop_w_const h1 hs1
  have hcki := stop_sound' h2 hs2
  have hp := round_stop_p hs2
  -- the entries of W1 and δ1
  have hW1get : ∀ j < C.n, (W1Of C.n i0 W).getD j ([], 1) =
      if (orderOf C.n i0).getD j 0 = i0 then ((List.range C.n).map fun r => if r = 0 then (1 : Poly K) else 0, 1)
      else W.getD ((orderOf C.n i0).getD j 0) ([], 1) := by
    intro j hj
    simp only [W1Of, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : j < (orderOf C.n i0).length),
      Option.map_some, Option.getD_some]
  have hδget : ∀ j < C.n, (δ1Of C.n i0 δ).getD j 0 = δ.getD ((orderOf C.n i0).getD j 0) 0 := by
    intro j hj
    simp only [δ1Of, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega : j < (orderOf C.n i0).length),
      Option.map_some, Option.getD_some]
  have hn1 : 0 < C.n := by omega
  unfold AC.checkAccept
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, hcki⟩, hp⟩, hδl⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · unfold checkMax; simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]; exact ⟨⟨hck, hw0⟩, hw⟩
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    have := hδget 0 hn1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simp only [Option.getD_some] at this
    rw [this, (orderOf_getD hi0 hn1).2.1 rfl, hδ0]; rfl
  · intro i hi
    by_cases h0 : i = 0
    · left; simp [h0]
    · right
      rw [hδget i hi]
      exact hpos _ (orderOf_getD hi0 hi).1 ((orderOf_getD hi0 hi).2.2 h0)
  · rw [obOf_num _ 0 (by omega), obOf_den _ 0 (by omega), hW1get 0 hn1, if_pos ((orderOf_getD hi0 hn1).2.1 rfl)]
    simp [lget, List.getD_eq_getElem?_getD, hn1]
  · intro r hr
    by_cases h0 : r = 0
    · left; simp [h0]
    · right
      rw [obOf_num _ 0 (by omega), hW1get 0 hn1, if_pos ((orderOf_getD hi0 hn1).2.1 rfl)]
      by_cases hrn : r < C.n
      · simp [lget, List.getD_eq_getElem?_getD, hrn, h0]
      · simp only [lget, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_none_iff.2 (by simp; omega)]; rfl
  · intro j hj
    rw [obOf_num _ j (by omega), obOf_den _ j (by omega), obOf_num _ j (by omega), obOf_den _ j (by omega)]
    have hWinf : (WinfOf C i0 W δ).getD j ([], 1) =
        infElt C.infExp C.n ((W1Of C.n i0 W).getD j ([], 1)) ((δ1Of C.n i0 δ).getD j 0) := by
      simp [WinfOf, List.getD_eq_getElem?_getD, hj]
    rw [hWinf]
    apply infElt_rel
    have := (h1.den j hj).1
    rwa [obOf_den _ j (by omega)] at this

/-- What Trager's normalization (T8) and the maximality of the re-run bases must supply, for the finite basis `B`
and the local basis `Bi` at infinity that the two Round-2 runs return: `trager` returns `(W, kk)` with `h = 1`
(`kk` of length `n`), and for the producer's `δ = 0` index the normalized finite basis and the basis at infinity
satisfy the re-runs' invariants and contain every integral element. -/
def TragerFacts' (C : Curve K) (p : Poly K) (tfuel : ℕ) (B Bi : OrderBasis K) : Prop :=
  ∃ W kk, trager (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n
      (max tfuel (tragerFuel (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n (eltsOf B C.n))) (eltsOf B C.n) =
        some (W, kk) ∧ hOfK kk = 1 ∧ kk.length = C.n ∧
    ∀ i0, (List.range C.n).find? (fun i => (kk.map fun k => -k).getD i 0 == 0) = some i0 →
      R2Inv C (obOf (W1Of C.n i0 W)) p ∧
      (∀ x : FF C, IsIntegral (Polynomial K) x → x ∈ (obOf (W1Of C.n i0 W)).spanR C) ∧
      R2InvLoc C.atInf (obOf (WinfOf C i0 W (kk.map fun k => -k))) pXK ∧
      (∀ x : FF C.atInf, IsIntegral (Polynomial K) x →
        algebraMap (Polynomial K) (FF C.atInf) (tp pXK) * x ∈ (obOf (WinfOf C i0 W (kk.map fun k => -k))).spanR C.atInf →
        x ∈ (obOf (WinfOf C i0 W (kk.map fun k => -k))).spanR C.atInf)

/-- **Steps 3–4 accept**, given `TragerFacts`. -/
theorem decideFrom_spec' [CharZero K] {C : Curve K} {p : Poly K} {fuel fueli tfuel : ℕ} {B Bi : OrderBasis K}
    (hfuel : 1 ≤ fuel) (hfueli : 1 ≤ fueli) (hT : TragerFacts' C p tfuel B Bi) :
    ∃ B' mc Bi' mci δ', decideFrom C p fuel fueli tfuel B Bi = .accept B' mc Bi' mci δ' ∧
      AC.checkAccept C B' mc Bi' mci δ' = true := by
  obtain ⟨W, kk, htr, hh, hkl, hre⟩ := hT
  obtain ⟨i0, hfind, hpos⟩ := find_of_hOfK hkl hh
  obtain ⟨h1, hm1, h2, hm2⟩ := hre i0 hfind
  obtain ⟨B', mc, Bi', mci, δ', hacc, hck⟩ := acceptStep_spec' hfind hfuel hfueli hpos h1 hm1 h2 hm2
  refine ⟨B', mc, Bi', mci, δ', ?_, hck⟩
  unfold decideFrom
  simp only [htr, hh, if_true]
  exact hacc

/-- **T9, conditional on T8:** on an absolutely irreducible input, if Trager's facts hold for the bases the two
Round-2 runs return, `absIrrDecide` accepts with a certificate passing `checkAccept`. -/
theorem absIrrDecide_complete_of' [CharZero K] {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hA : AbsIrr C)
    (hT : ∀ B mc Bi mci,
      round2 C (sqfree (discPow C)) ((discPow C).natDegree / 2 + 2) (powBasis C.n) = some (B, mc) →
      round2 C.atInf pXK ((discPow C.atInf).natDegree / 2 + 2) (powBasis C.n) = some (Bi, mci) →
      TragerFacts' C (sqfree (discPow C)) (4 * C.n * ((discPow C).natDegree + (discPow C.atInf).natDegree + 4)) B Bi) :
    ∃ B mc Bi mci δ, absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true := by
  have hd := discOf_powBasis_ne_zero hA hn hl
  have hdi := discOf_atInf_powBasis_ne_zero hA hn hl
  obtain ⟨B, mc, Bi, mci, h1, -, h2, -⟩ := absIrrDecide_rounds hn hl hd hdi
  rw [absIrrDecide_eq_decideFrom hd h1 h2]
  exact decideFrom_spec' (by omega) (by omega) (hT B mc Bi mci h1 h2)

end AcceptP

section Assemble

open Risch.GC.KR

/-- The local basis's facts used by `H⁰`: independence, structure constants, coordinates of `1`. -/
theorem bi_facts (C : Curve K) {Bi : OrderBasis K} {mci : MaxCert K} [Nontrivial (FF C.atInf)]
    (hmci : checkMaxAt C.atInf Bi mci = true) :
    LinearIndependent (RatFunc K) (fun j : Fin C.atInf.n => Bi.elemR C.atInf j) ∧
    (∀ i j : Fin C.atInf.n, Bi.elemR C.atInf i * Bi.elemR C.atInf j =
      ∑ k : Fin C.atInf.n, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K) (RatFunc K)
        (CPolynomial.toPoly (m3 mci i j (k : ℕ)))) * Bi.elemR C.atInf k) ∧
    (1 : FF C.atInf) = ∑ j : Fin C.atInf.n, algebraMap (RatFunc K) (FF C.atInf) (algebraMap (Polynomial K)
      (RatFunc K) (CPolynomial.toPoly (lget mci.one (j : ℕ)))) * Bi.elemR C.atInf j := by
  have hfI := checkMaxAt_basis hmci
  have hel : ∀ j : Fin C.atInf.n, Bi.elemR C.atInf j = bE C.atInf Bi j := fun j =>
    elem_eq C.atInf Bi j (hfI.order.len j j.2)
  refine ⟨?_, fun i j => ?_, ?_⟩
  · have := (bK hfI).linearIndependent
    rwa [show ⇑(bK hfI) = fun j => Bi.elemR C.atInf j from funext fun j => by rw [bK_apply, bv_eq_elem hfI]] at this
  · rw [hel, hel, hfI.order.mul i i.2 j j.2, ← Fin.sum_univ_eq_sum_range (fun k => algebraMap (Polynomial K) (FF C.atInf)
      (CPolynomial.toPoly (m3 mci i j k)) * bE C.atInf Bi k) C.atInf.n]
    exact Finset.sum_congr rfl fun k _ => by rw [hel, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]
  · rw [hfI.order.one, ← Fin.sum_univ_eq_sum_range (fun j => algebraMap (Polynomial K) (FF C.atInf)
      (CPolynomial.toPoly (lget mci.one j)) * bE C.atInf Bi j) C.atInf.n]
    exact Finset.sum_congr rfl fun k _ => by rw [hel, IsScalarTower.algebraMap_apply (Polynomial K) (RatFunc K) (FF C.atInf)]

/-- What remains at infinity: the basis `z^δ·W1` at `t` satisfies the local invariant and is maximal at `t`. -/
def InfFacts (C : Curve K) (i0 : ℕ) (W : List (Elt K)) (kk : List ℤ) : Prop :=
  R2InvLoc C.atInf (obOf (WinfOf C i0 W (kk.map fun k => -k))) pXK ∧
    ∀ x : FF C.atInf, IsIntegral (Polynomial K) x →
      algebraMap (Polynomial K) (FF C.atInf) (tp pXK) * x ∈ (obOf (WinfOf C i0 W (kk.map fun k => -k))).spanR C.atInf →
        x ∈ (obOf (WinfOf C i0 W (kk.map fun k => -k))).spanR C.atInf

/-- **T9 modulo the facts at infinity**: on an absolutely irreducible input, if the basis at infinity built from
Trager's output satisfies `InfFacts`, `absIrrDecide` accepts with a certificate passing `checkAccept`. Everything
else (T8, `h = 1`, the δ = 0 element, the finite re-run) is proved. -/
theorem absIrrDecide_complete_mod_inf [CharZero K] {C : Curve K} (hn : 2 ≤ C.n) (hl : C.low.length = C.n)
    (hA : AbsIrr C)
    (hInf : ∀ (B : OrderBasis K) (mc : MaxCert K) (Bi : OrderBasis K) (mci : MaxCert K) (W : List (Elt K))
      (kk : List ℤ) (i0 : ℕ) (c : K),
      R2Inv C B (sqfree (discPow C)) → checkMax C B mc = true →
      R2InvLoc C.atInf Bi pXK → checkMaxAt C.atInf Bi mci = true → mci.p = pXK →
      W.length = C.n → (∀ e ∈ W, e.2 ≠ 0) → (∀ e ∈ W, e.1.length ≤ C.n) → eltSpan C C.n W = B.spanR C →
      (RM Bi C.infExp C.n W).det ≠ 0 →
      (Matrix.of fun i j : Fin C.n =>
        (RM Bi C.infExp C.n W i j).coeff (kv (Bi := Bi) (E := C.infExp) (n := C.n) W i)).det ≠ 0 →
      kk = (W.map fun e => kRow (locCoords (mkSolver (numMat Bi C.n) C.n) Bi C.infExp C.n e)).map (·.1) →
      hOfK kk = 1 → i0 < C.n → (kk.map fun k => -k).getD i0 0 = 0 → c ≠ 0 →
      eltVal C (W.getD i0 ([], 1)) = algebraMap K (FF C) c → InfFacts C i0 W kk) :
    ∃ B mc Bi mci δ, absIrrDecide C = .accept B mc Bi mci δ ∧ AC.checkAccept C B mc Bi mci δ = true := by
  refine absIrrDecide_complete_of' hn hl hA fun B mc Bi mci h1 h2 => ?_
  have hd := discOf_powBasis_ne_zero hA hn hl
  have hdi := discOf_atInf_powBasis_ne_zero hA hn hl
  haveI : Nontrivial (FF C) := nontrivial_FF C hl (by omega)
  have hl' : C.atInf.low.length = C.atInf.n := by simp [Curve.atInf, hl]
  haveI : Nontrivial (FF C.atInf) := nontrivial_FF C.atInf hl' (by show 1 ≤ C.n; omega)
  -- the invariants of the two runs (round2 is deterministic)
  obtain ⟨hsq, -, hdv, -⟩ := sqfree_spec hd
  have h0 : R2Inv C (powBasis C.n) (sqfree (discOf C (powBasis C.n))) := (powBasis_inv hn hl hsq hd).toInv hdv
  obtain ⟨B', c', e1, hBinv, hBstop⟩ := round2_glob _ _ h0 (show discDeg C (powBasis C.n) / 2 + 1 ≤
    (discOf C (powBasis C.n)).natDegree / 2 + 2 by unfold discDeg; omega)
  rw [← discPow_eq] at e1
  rw [e1] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  have hmc : checkMax C B' c' = true := by
    obtain ⟨hw1, hw2⟩ := stop_w_const hBinv hBstop
    simp only [checkMax, stop_sound' hBinv.toLoc hBstop, hw1, hw2, Bool.true_and, beq_self_eq_true, bne_iff_ne, ne_eq,
      not_false_eq_true, decide_true, Bool.and_self]
  have hsqX : Squarefree (CPolynomial.toPoly (pXK : Poly K)) := by
    rw [show CPolynomial.toPoly (pXK : Poly K) = Polynomial.X from CPolynomial.X_toPoly]
    exact Polynomial.irreducible_X.squarefree
  have h0i : R2InvLoc C.atInf (powBasis C.n) pXK := powBasis_inv (C := C.atInf) hn hl' hsqX hdi
  obtain ⟨Bi', ci', e2, hBiinv, hrstop, hBichk⟩ := round2_loc _ _ h0i (show discDeg C.atInf (powBasis C.n) / 2 + 1 ≤
    (discOf C.atInf (powBasis C.n)).natDegree / 2 + 2 by unfold discDeg; omega)
  rw [show discOf C.atInf (powBasis C.n) = discPow C.atInf from rfl] at e2
  rw [e2] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  -- Trager's facts
  obtain ⟨W, kk, htr, hh, hkl, hWl, hWd, hspanW, hRM, hN, hkk⟩ :=
    trager_run_facts C hA hn hl hBinv hmc hBiinv hBichk (4 * C.n * ((discPow C).natDegree + (discPow C.atInf).natDegree + 4))
  refine ⟨W, kk, htr, hh, hkl, fun i0 hfind => ?_⟩
  have hi0 : i0 < C.n := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
  have hδ0 : (kk.map fun k => -k).getD i0 0 = 0 := by have := List.find?_some hfind; simpa using this
  have hk0 : kv (Bi := Bi') (E := C.infExp) (n := C.n) W i0 = 0 := by
    have e := kk_getD (Bi := Bi') (E := C.infExp) (n := C.n) W hWl i0 hi0
    rw [← hkk] at e
    rw [← e]
    have : (kk.map fun k => -k).getD i0 0 = -(kk.getD i0 0) := by
      rw [List.getD_eq_getElem _ _ (by simp [hkl, hi0]), List.getD_eq_getElem _ _ (by simp [hkl, hi0])]; simp
    omega
  obtain ⟨hli, hm, ho⟩ := bi_facts C hBichk
  have hdetBi : (ofL (numMat Bi' C.n) C.n C.n).det ≠ 0 := hBiinv.det
  have hdenBi : ∀ j : Fin C.n, lget Bi'.den j ≠ 0 := fun j => (hBiinv.den j j.2).1
  have hd : ∀ i : Fin C.n, (W.getD i ([], 1)).2 ≠ 0 := dF_of W hWl hWd
  have hspan : ∀ x : FF C, IsIntegral (Polynomial K) x ↔ x ∈ eltSpan C C.n W := fun x => by
    rw [hspanW, span_eq_integralClosure_red C B' c' hmc, Subalgebra.mem_toSubmodule, mem_integralClosure_iff]
  obtain ⟨c, hc0, hc⟩ := const_of_k0 C Bi' _ hm _ ho hA hn hl hdetBi hdenBi W hWl hd hspan hli hRM hN ⟨i0, hi0⟩ hk0
  have hWlen : ∀ e ∈ W, e.1.length ≤ C.n := trager_len _ Bi' C.infExp C.n _ (eltsOf B' C.n) W kk (by
    intro e he
    simp only [eltsOf, List.mem_map, List.mem_range] at he
    obtain ⟨j, hj, rfl⟩ := he
    exact (hBinv.den j hj).2) htr
  obtain ⟨hW1, hmax1⟩ := W1_inv C Bi' hBinv hmc hdetBi hdenBi W hWl hWd hWlen hspanW hli hRM hi0 hc0 hc
  obtain ⟨hWinf, hmax2⟩ := hInf B' c' Bi' ci' W kk i0 c hBinv hmc hBiinv hBichk (round_stop_p hrstop) hWl hWd hWlen hspanW hRM hN hkk hh hi0
    hδ0 hc0 hc
  exact ⟨hW1, hmax1, hWinf, hmax2⟩

end Assemble

end Risch.GC.R2
