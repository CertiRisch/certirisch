import Risch.GC.C6a.Taylor

/-!
# ADR 0065 C6a-2 (§26.2, §26.7–§26.9): `taylorCKc` is `taylorCK` under the run's checks

* `yA_eq_of_check`: a checked `y_A` with every `dⱼ(x_A) ≠ 0` is `χ_A(y)`.
  Route (uniqueness without determinants): write `y = Σᵢ cᵢwᵢ` (C5b's `coordO`), so with `P = ∏ⱼ dⱼ`,
  `H(x, Y) := Σᵢ cᵢ·(P/dᵢ)·Σᵣ nᵢᵣYʳ − P·Y` vanishes at `y` (`dᵢwᵢ = Σᵣ nᵢᵣyʳ`). `F` is monic and is `y`'s minimal
  polynomial over `K(x)`, so `F ∣ H` in `K[x][Y]` (Gauss: `Polynomial.map_dvd_map`). At a checked `(x_A, y_A')`,
  `F(x_A, y_A') = 0`, so `0 = H(x_A, y_A') = P(x_A)·(Σᵢ cᵢ(x_A)aᵢ − y_A')`, and `Σᵢ cᵢ(x_A)aᵢ = χ_A(y)`.
* `taylorCKc_eq` (C6-8): P2's agreement lemmas (`ag_*`, `branchK_eq`), C6-7de's `branchC_eq_WA`, `toPoly_madjK`.
* `genericA_of_nonWeier`: L8-C's factors `D·∏ⱼdⱼ·q₂` (`F_y⁻¹ = Q₂(x, y)/q₂`) give `Rg`.
-/

set_option linter.unusedVariables false
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6a

open CompPoly Risch Polynomial
local notation "tp" => CPolynomial.toPoly

section Taylor

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

open Risch.GC.C5b.OverK Risch.GC.C5c.OverK Risch.AlgC.M4.P2 Risch.GC.K
open Risch.GC.C5b (holoIdxC TabAlg)

/-! ### The uniqueness of `y_A` -/

section Unique

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
  (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)

/-- `y`'s coordinates in C1's basis. -/
noncomputable def cY (i : Fin C.n) : K[X] := TabAlg.coord (coordO hA ⟨yF C, yF_mem_OC⟩) i

/-- `H(x, Y) = Σᵢ cᵢ·(∏_{j≠i} dⱼ)·Σᵣ nᵢᵣYʳ − (∏ⱼ dⱼ)·Y`. -/
noncomputable def HY : K[X][X] :=
  (∑ i : Fin C.n, Polynomial.C (cY hA i * ∏ j ∈ Finset.univ.erase i, tp (lget B.den j)) *
    ∑ r ∈ Finset.range C.n, Polynomial.C (tp (lget (B.num.getD i []) r)) * X ^ r) -
  Polynomial.C (∏ j : Fin C.n, tp (lget B.den j)) * X

lemma HY_eval : (HY hA).eval₂ (algebraMap K[X] (FF C)) (yF C) = 0 := by
  have hy := InB_coordO hA ⟨yF C, yF_mem_OC⟩
  unfold InBK at hy
  simp only [HY, eval₂_sub, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X, eval₂_pow]
  rw [sub_eq_zero]
  have h : ∀ i : Fin C.n, algebraMap K[X] (FF C) (cY hA i * ∏ j ∈ Finset.univ.erase i, tp (lget B.den j)) *
      ∑ r ∈ Finset.range C.n, algebraMap K[X] (FF C) (tp (lget (B.num.getD i []) r)) * yF C ^ r =
      (cY hA i • B.elemR C i) * algebraMap K[X] (FF C) (∏ j : Fin C.n, tp (lget B.den j)) := by
    intro i
    rw [← elemR_mul_den hA i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Algebra.smul_def]
    simp only [map_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => h i, ← Finset.sum_mul, mul_comm]
  congr 1
  exact hy.symm

lemma toPoly_dvd_HY : C.toPoly ∣ HY hA := by
  rw [← Polynomial.map_dvd_map (algebraMap K[X] (RatFunc K)) (IsFractionRing.injective K[X] (RatFunc K))
    (Risch.GC.K.toPoly_monic C), ← AdjoinRoot.mk_eq_zero]
  show AdjoinRoot.mk C.toPolyK ((HY hA).map (algebraMap K[X] (RatFunc K))) = 0
  rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_def, Polynomial.eval₂_map, ← IsScalarTower.algebraMap_eq]
  exact HY_eval hA

/-- `evalAt` is multiplicative. -/
lemma evalAt_mul (F G : K[X][X]) (x y : K) :
    Risch.AlgC.M4.evalAt (F * G) x y = Risch.AlgC.M4.evalAt F x y * Risch.AlgC.M4.evalAt G x y := by
  simp only [Risch.AlgC.M4.evalAt, Polynomial.map_mul, eval_mul]

/-- **Uniqueness of `y_A`**: a root `y'` of `F(x_A, ·)` with `dᵢ(x_A)·aᵢ = Σᵣ nᵢᵣ(x_A)·y'ʳ` for every `i` is
`Σᵢ cᵢ(x_A)·aᵢ`, if every `dⱼ(x_A) ≠ 0`. -/
lemma eq_of_lin (xA : K) (a : List K) (y' : K) (hF : Risch.AlgC.M4.evalAt C.toPoly xA y' = 0)
    (hlin : ∀ i : Fin C.n, (tp (lget B.den i)).eval xA * a.getD i 0 =
      ∑ r ∈ Finset.range C.n, (tp (lget (B.num.getD i []) r)).eval xA * y' ^ r)
    (hden : ∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0) :
    y' = ∑ i : Fin C.n, (cY hA i).eval xA * a.getD i 0 := by
  obtain ⟨Q, hQ⟩ := toPoly_dvd_HY hA
  have h0 : Risch.AlgC.M4.evalAt (HY hA) xA y' = 0 := by rw [hQ, evalAt_mul, hF, zero_mul]
  simp only [HY, Risch.AlgC.M4.evalAt, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, eval_sub, eval_finsetSum, eval_mul, eval_C, eval_pow,
    eval_X, coe_evalRingHom] at h0
  have hP : (∏ j : Fin C.n, tp (lget B.den j)).eval xA ≠ 0 := by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hden j
  have h1 : ∀ i : Fin C.n, (cY hA i).eval xA * (∏ j ∈ Finset.univ.erase i, tp (lget B.den j)).eval xA *
      ∑ r ∈ Finset.range C.n, (tp (lget (B.num.getD i []) r)).eval xA * y' ^ r =
      (∏ j : Fin C.n, tp (lget B.den j)).eval xA * ((cY hA i).eval xA * a.getD i 0) := by
    intro i
    rw [← hlin i, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), eval_mul]
    ring
  rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ← mul_sub, mul_eq_zero] at h0
  rcases h0 with h | h
  · exact absurd h hP
  · exact (sub_eq_zero.1 h).symm

/-- `χ_A(y) = Σᵢ cᵢ(x_A)·aᵢ`. -/
lemma yA_eq_sum (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true) :
    yA hA xA a hPA = ∑ i : Fin C.n, (cY hA i).eval xA * a.getD i 0 := rfl

end Unique

/-! ### Reading the run's checks -/

lemma checkYA_spec {C : Curve K} {B : OrderBasis K} {xA : K} {a : List K} {yA' : K}
    (hy : checkYA C B xA a yA' = true) :
    Risch.AlgC.M4.evalAt C.toPoly xA yA' = 0 ∧ ∀ i : Fin C.n, (tp (lget B.den i)).eval xA * a.getD i 0 =
      ∑ r ∈ Finset.range C.n, (tp (lget (B.num.getD i []) r)).eval xA * yA' ^ r := by
  simp only [checkYA, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hy
  refine ⟨by rw [← bivL_csC, ← evalK_eq]; exact hy.1, fun i => ?_⟩
  have h := hy.2 i i.2
  rw [Risch.AlgC.M2.nm_sum_range] at h
  simpa only [CPolynomial.eval_toPoly] using h

lemma genericA_spec {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {xA yA' : K}
    (hg : genericA C B mc xA yA' = true) :
    (∀ j : Fin C.n, (tp (lget B.den j)).eval xA ≠ 0) ∧ (tp (discBK C.n mc)).eval xA ≠ 0 ∧
      Risch.AlgC.M4.evalAt (derivative C.toPoly) xA yA' ≠ 0 := by
  simp only [genericA, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range] at hg
  obtain ⟨⟨hd, hD⟩, hf⟩ := hg
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have := hd j j.2; rwa [CPolynomial.eval_toPoly] at this
  · rwa [CPolynomial.eval_toPoly] at hD
  · rwa [fy_eq] at hf

/-- **C6a-2: the checked `y_A` is `χ_A(y)`.** -/
theorem yA_eq_of_check {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (yA' : K) (hy : checkYA C B xA a yA' = true)
    (hg : genericA C B mc xA yA' = true) : yA' = yA hA xA a hPA := by
  obtain ⟨hF, hlin⟩ := checkYA_spec hy
  rw [yA_eq_sum]
  exact eq_of_lin hA xA a yA' hF hlin (genericA_spec hg).1

/-! ### `taylorCKc` is `taylorCK` -/

/-- A folded sum of series agrees with the sum. -/
lemma ag_foldl (N n : ℕ) (f : ℕ → List K) (F : ℕ → PowerSeries K) (h : ∀ j < n, Ag N (f j) (F j)) :
    Ag N ((List.range n).foldl (fun acc j => sAddK N acc (f j)) (sConstK N 0)) (∑ j ∈ Finset.range n, F j) := by
  induction n with
  | zero => simpa using ag_const N (0 : K)
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    exact ag_add (ih fun j hj => h j (by omega)) (h m (by omega))

/-- **C6a-2: `taylorCKc` is `taylorCK`** (C6-8), under the run's checks. -/
theorem taylorCKc_eq {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K} {mc mci : MaxCert K}
    {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (xA : K) (a : List K)
    (hPA : checkPtAK C.n mc xA a = true) (yA' : K) (hy : checkYA C B xA a yA' = true)
    (hg : genericA C B mc xA yA' = true) (d : ℕ) :
    taylorCKc C B mc xA yA' δ d = taylorCK C.n mc xA a δ d := by
  obtain ⟨hden, hD, hfy'⟩ := genericA_spec hg
  have hyy := yA_eq_of_check hA xA a hPA yA' hy hg
  have hfy : Risch.AlgC.M4.evalAt (derivative C.toPoly) xA (yA hA xA a hPA) ≠ 0 := by rw [← hyy]; exact hfy'
  have hbr := branchC_eq_WA hA xA a hPA hden hfy
  obtain ⟨hB, hB0⟩ := Risch.AlgC.M4.branchA_spec C xA (yA hA xA a hPA) (evalAt_yA hA xA a hPA) hfy
  set Ys := Risch.AlgC.M4.branchA C xA (yA hA xA a hPA) with hYs
  have hagY : Ag d (branchK d (csC C) xA yA' (sgetK (sBivK 1 (csD (csC C)) (xsK xA) [yA']) 0)) Ys := by
    rw [branchK_eq (csC C) xA yA' _ Ys (by rw [bivL_csC]; exact hB) (hB0.trans hyy.symm)
      (by rw [fy_eq, bivL_csC]) (by rw [fy_eq]; exact hfy') d]
    exact fun i hi => sgetK_range d _ i hi
  set Yl := branchK d (csC C) xA yA' (sgetK (sBivK 1 (csD (csC C)) (xsK xA) [yA']) 0)
  have hW : ∀ (j : ℕ) (hj : j < C.n), Ag d (sMulK d ((List.range C.n).foldl (fun acc r =>
        sAddK d acc (sMulK d (sPolyK d (lget (B.num.getD j []) r) (xsK xA)) (sPowK d Yl r))) (sConstK d 0))
      (sInvK d (sPolyK d (lget B.den j) (xsK xA)))) (WA xA B Ys ⟨j, hj⟩) := fun j hj =>
    ag_mul (ag_foldl d C.n _ (fun r => atAK xA (tp (lget (B.num.getD j []) r)) * Ys ^ r)
      (fun r _ => ag_mul (ag_poly _ (ag_xs d xA)) (ag_pow hagY r)))
      (ag_inv (ag_poly _ (ag_xs d xA)) (by rw [cc_atA]; exact hden ⟨j, hj⟩))
  have hDinv : Ag d (sInvK d (sPolyK d (discBK C.n mc) (xsK xA))) (atAK xA (tp (discBK C.n mc)))⁻¹ :=
    ag_inv (ag_poly _ (ag_xs d xA)) (by rw [cc_atA]; exact hD)
  rw [taylorC_eq]
  simp only [taylorCKc]
  refine List.map_congr_left fun ia hia => List.map_congr_left fun k hk => ?_
  obtain ⟨hi, -, -⟩ := mem_holoIdxC hia
  rw [List.mem_range] at hk
  set F : ℕ → PowerSeries K := fun j => if hj : j < C.n then
    atAK xA ((Risch.GC.K.toMat (trMK mc C.n) C.n).adjugate ⟨ia.1, hi⟩ ⟨j, hj⟩) * WA xA B Ys ⟨j, hj⟩ else 0
  have hsum := ag_foldl d C.n (fun j => sMulK d (sPolyK d (madjK (trMK mc C.n) C.n ia.1 j) (xsK xA))
      (sMulK d ((List.range C.n).foldl (fun acc r =>
        sAddK d acc (sMulK d (sPolyK d (lget (B.num.getD j []) r) (xsK xA)) (sPowK d Yl r))) (sConstK d 0))
      (sInvK d (sPolyK d (lget B.den j) (xsK xA))))) F fun j hj => by
    have e := ag_poly (madjK (trMK mc C.n) C.n ia.1 j) (ag_xs d xA)
    rw [show madjK (trMK mc C.n) C.n ia.1 j = madjK (trMK mc C.n) C.n (⟨ia.1, hi⟩ : Fin C.n) (⟨j, hj⟩ : Fin C.n)
      from rfl, toPoly_madjK] at e
    simp only [F, hj, ↓reduceDIte]
    exact ag_mul (N := d) (A := atAK xA _) e (hW j hj)
  have hF : ∑ j ∈ Finset.range C.n, F j = ∑ j : Fin C.n, if h : ia.1 < C.n then
      atAK xA ((Risch.GC.K.toMat (trMK mc C.n) C.n).adjugate ⟨ia.1, h⟩ j) * branchCK C.n mc xA a j else 0 := by
    rw [Finset.sum_range, hbr]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, j.2, hi, ↓reduceDIte]
  rw [(ag_mul (ag_mul (ag_pow (ag_xs d xA) ia.2) hsum) hDinv) k hk, hF]
  rfl

/-! ### The run's checks cost no completeness -/

set_option synthInstance.maxHeartbeats 200000 in
/-- **C6a-2: an L8-generic point passes `genericA`** (so the run's check costs no completeness: C6-7de's E1 `Rp`
absorbs its factors). -/
theorem genericA_of_nonWeier {C : Curve K} [Fact (Irreducible C.toPolyK)] {B Bi : OrderBasis K}
    {mc mci : MaxCert K} {δ : List ℤ} (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    ∃ Rg : K[X], Rg ≠ 0 ∧ ∀ (xA : K) (a : List K) (hPA : checkPtAK C.n mc xA a = true), Rg.eval xA ≠ 0 →
      genericA C B mc xA (yA hA xA a hPA) = true ∧ checkYA C B xA a (yA hA xA a hPA) = true := by
  obtain ⟨Q2, q2, hq2, h2⟩ := exists_biv ((FyF C)⁻¹)
  refine ⟨_, R_ne_zero hA one_ne_zero hq2, fun xA a hPA hR => ?_⟩
  obtain ⟨hD, hden, -, hq2A⟩ := R_eval_ne_zero hR
  have hfy := fy_ne_zero_of_q2 hA xA a hPA h2 hq2A
  refine ⟨?_, ?_⟩
  · simp only [genericA, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨fun j hj => ?_, ?_⟩, ?_⟩
    · rw [CPolynomial.eval_toPoly]; exact hden ⟨j, hj⟩
    · rw [CPolynomial.eval_toPoly]; exact hD
    · rw [fy_eq]; exact hfy
  · simp only [checkYA, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
    refine ⟨by rw [evalK_eq, bivL_csC]; exact evalAt_yA hA xA a hPA, fun i hi => ?_⟩
    have hχ := congrArg (chiA hA xA a hPA) (elemR_mul_den_O hA ⟨i, hi⟩)
    simp only [map_mul, map_sum, map_pow, chiA_elemR, chiA_algebraMap] at hχ
    rw [Risch.AlgC.M2.nm_sum_range]
    simp only [CPolynomial.eval_toPoly]
    rw [mul_comm]
    exact hχ

end Taylor

end Risch.GC.C6a
