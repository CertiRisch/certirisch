import Risch.GCInt5b.ZEval
import Risch.GCInt5.Sound

/-!
# GI5b-S1 (ADR 0043): the evaluation bridge

At a root `α` of `R`, coordinates over `ℚ[x][z]` evaluate to `L` (`GReal.sZ`). `prodZ` evaluates to
the product (`GReal.sZ_prodZ`: the basis's structure constants, from `bv_mul` through `R.toFF`);
the derivative goes one `z`-power at a time (`z ↦ α` is a constant, `GReal.const`), through ADR
0032's `deriv_val`. With `checkRoot`'s product check, `u(α)·u⁻¹(α) = 1`, so `u(α) ≠ 0` and `ldZ`
evaluates to `u(α)′/u(α)` (GI5b-S1, `GReal.ldZ_eval`).
-/

set_option linter.unusedSectionVars false

universe u

open Polynomial CompPoly
open scoped Differential

namespace Risch.GCInt

open Risch.GC

local notation "tp" => CPolynomial.toPoly

variable {inp : GInput} {Ck L : Type u} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L]
  [Differential L] [Algebra Ck L] [CharZero L]

/-- `Σₖ wₖ(x, α)·bₖ` in `L`. -/
noncomputable def GReal.sZ (R : GReal inp Ck L) (B : OrderBasis) (w : List ZX) (α : Ck) : L :=
  ∑ k ∈ Finset.range inp.C.n, R.vz (rzL w k) α * R.bL B k

lemma GReal.eValZ_eq (R : GReal inp Ck L) (B : OrderBasis) (e : List ZX × PQ) (α : Ck) :
    R.eValZ B e α = R.sZ B e.1 α / R.vx e.2 := rfl

/-- **The basis's structure constants in `L`.** -/
lemma GReal.bL_mul (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} (hmax : checkMaxAt inp.C B mc = true) {i j : ℕ} (hi : i < inp.C.n)
    (hj : j < inp.C.n) :
    R.bL B i * R.bL B j = ∑ k ∈ Finset.range inp.C.n, R.vx (m3 mc i j k) * R.bL B k := by
  have h := congrArg R.toFF (bv_mul (C := inp.C) (B := B) hmax ⟨i, hi⟩ ⟨j, hj⟩)
  simp only [bv, map_mul, R.toFF_bE, map_sum] at h
  rw [h, ← Fin.sum_univ_eq_sum_range (fun k => R.vx (m3 mc i j k) * R.bL B k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, map_mul, mm, R.toFF_ιA, R.toFF_bE]

/-- `Σₖ oneₖ·bₖ = 1` in `L`. -/
lemma GReal.sum_one_bL (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} (hmax : checkMaxAt inp.C B mc = true) :
    ∑ k ∈ Finset.range inp.C.n, R.vx (lget mc.one k) * R.bL B k = 1 := by
  have h := congrArg R.toFF (vecL_one (C := inp.C) (B := B) hmax)
  rw [vecL, map_sum, map_one] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range (fun k => R.vx (lget mc.one k) * R.bL B k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, map_mul, R.toFF_ιA, bv, R.toFF_bE]

lemma rzL_prodZ (n : ℕ) (mc : MaxCert) (P : PQ) (u v : List ZX) {k : ℕ} (hk : k < n) :
    rzL (prodZ n mc P u v) k = rzRed P ((((List.range n).flatMap fun i => (List.range n).map fun j =>
      (rzMul (rzL u i) (rzL v j)).map (· * m3 mc i j k))).foldl rzAdd []) := by
  simp [rzL, prodZ, List.getD_eq_getElem?_getD, hk]

/-- **`prodZ` coordinatewise at a root.** -/
lemma GReal.vz_prodZ (R : GReal inp Ck L) (mc : MaxCert) {P : PQ} (hP : P.natDegree ≠ 0) {α : Ck}
    (hα : α ∈ rootsZ Ck P) (n : ℕ) (u v : List ZX) {k : ℕ} (hk : k < n) :
    R.vz (rzL (prodZ n mc P u v) k) α = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      R.vz (rzL u i) α * R.vz (rzL v j) α * R.vx (m3 mc i j k) := by
  rw [rzL_prodZ n mc P u v hk, R.vz_eq, eval_zP_rzRed _ P hP _ (R.rMonic_root hα), zP_foldl_rzAdd,
    zP_nil, zero_add, List.map_flatMap, list_sum_flatMap_range, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_map, list_sum_range_map, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Function.comp_apply]
  rw [zP_scale, zP_rzMul, eval_mul, eval_mul, eval_C, R.vxH_apply, R.vz_eq, R.vz_eq]

/-- **`prodZ` is the product at a root.** -/
theorem GReal.sZ_prodZ (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {mc : MaxCert} (hmax : checkMaxAt inp.C B mc = true) {P : PQ} (hP : P.natDegree ≠ 0) {α : Ck}
    (hα : α ∈ rootsZ Ck P) (u v : List ZX) :
    R.sZ B (prodZ inp.C.n mc P u v) α = R.sZ B u α * R.sZ B v α := by
  have lhs : R.sZ B (prodZ inp.C.n mc P u v) α = ∑ i ∈ Finset.range inp.C.n,
      ∑ j ∈ Finset.range inp.C.n, ∑ k ∈ Finset.range inp.C.n,
        R.vz (rzL u i) α * R.vz (rzL v j) α * (R.vx (m3 mc i j k) * R.bL B k) := by
    rw [GReal.sZ]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [R.vz_prodZ mc hP hα _ u v (Finset.mem_range.1 hk), Finset.sum_mul]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_mul .., Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [lhs, GReal.sZ, GReal.sZ, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.mul_sum, ← R.bL_mul hmax (Finset.mem_range.1 hi) (Finset.mem_range.1 hj)]
  ring

/-! ## The derivative, one `z`-power at a time -/

/-- The `zⁱ`-slice of coordinates over `ℚ[x][z]`. -/
def zSlice (n : ℕ) (u : List ZX) (i : ℕ) : List PQ := (List.range n).map fun j => rzGet (rzL u j) i

lemma le_foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact (le_max_left a b).trans (ih _)

lemma mem_le_foldl_max {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons b l ih =>
    rcases List.mem_cons.1 hx with rfl | h
    · exact (le_max_right a x).trans (le_foldl_max _ _)
    · exact ih h _

lemma rzL_length_le (u : List ZX) (k : ℕ) : (rzL u k).length ≤ (u.map List.length).foldl max 0 := by
  by_cases hk : k < u.length
  · have : rzL u k = u[k] := by simp [rzL, List.getD_eq_getElem?_getD, hk]
    rw [this]
    exact mem_le_foldl_max (List.mem_map.2 ⟨u[k], List.getElem_mem hk, rfl⟩) 0
  · have : rzL u k = [] := List.getD_eq_default _ _ (by omega)
    rw [this]; exact Nat.zero_le _

lemma GReal.vz_range (R : GReal inp Ck L) (a : ZX) (α : Ck) {M : ℕ} (hM : a.length ≤ M) :
    R.vz a α = ∑ i ∈ Finset.range M, R.vx (rzGet a i) * algebraMap Ck L α ^ i := by
  rw [GReal.vz]
  refine Finset.sum_subset (Finset.range_mono hM) fun i hi hni => ?_
  rw [rzGet_of_le (by simpa using hni)]
  simp [GReal.vx]

/-- `Σₖ wₖ bₖ = Σᵢ αⁱ·(Σₖ (wₖ)ᵢ bₖ)`, for slices up to a bound `M`. -/
lemma GReal.sZ_slices (R : GReal inp Ck L) (B : OrderBasis) (u : List ZX) (α : Ck) {M : ℕ}
    (hM : ∀ k, (rzL u k).length ≤ M) :
    R.sZ B u α = ∑ i ∈ Finset.range M, algebraMap Ck L α ^ i *
      ∑ k ∈ Finset.range inp.C.n, R.vx (lget (zSlice inp.C.n u i) k) * R.bL B k := by
  rw [GReal.sZ]
  rw [Finset.sum_congr rfl fun k _ => by rw [R.vz_range _ α (hM k), Finset.sum_mul]]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have : lget (zSlice inp.C.n u i) k = rzGet (rzL u k) i := by
    simp [zSlice, lget, List.getD_eq_getElem?_getD, Finset.mem_range.1 hk]
  rw [this]; ring

/-- ADR 0032's `deriv_val` in a realization. -/
lemma GReal.eVal_deriv (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {w : DerivW} (hw : checkDeriv inp.C B w = true) (H : BElt) (hH : H.d ≠ 0) :
    R.vx w.E * R.vx H.d ^ 2 * (R.eVal B H)′ =
      ∑ k ∈ Finset.range inp.C.n, R.vx (dcoord inp.C.n w H k) * R.bL B k := by
  have h := congrArg R.toFF (deriv_val hw H hH)
  rw [map_mul, map_mul, map_pow, R.toFF_ιA, R.toFF_ιA, R.toFF_deriv, R.toFF_val, map_sum] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, R.toFF_ιA, R.toFF_bE]

/-- **The derivative of `Σᵢ αⁱ·Uᵢ`** (`α` a constant): the coordinates `ldZ` computes. -/
lemma GReal.sZ_dcoords (R : GReal inp Ck L) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis}
    {w : DerivW} (hw : checkDeriv inp.C B w = true) (u : List ZX) (δ : PQ) (hδ : δ ≠ 0) (α : Ck)
    {M : ℕ} (hM : ∀ k, (rzL u k).length ≤ M) :
    R.sZ B ((List.range inp.C.n).map fun k => (List.range M).map fun i =>
        dcoord inp.C.n w ⟨zSlice inp.C.n u i, δ⟩ k) α =
      R.vx w.E * R.vx δ ^ 2 * (R.sZ B u α / R.vx δ)′ := by
  have hU : R.sZ B u α / R.vx δ = ∑ i ∈ Finset.range M,
      algebraMap Ck L α ^ i * R.eVal B ⟨zSlice inp.C.n u i, δ⟩ := by
    rw [R.sZ_slices B u α hM, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GReal.eVal, mul_div_assoc]
  rw [hU, map_sum, Finset.mul_sum]
  have hc : ∀ i, (algebraMap Ck L α ^ i)′ = 0 := fun i => by rw [← map_pow]; exact R.const _
  simp only [Derivation.leibniz, hc, smul_eq_mul]
  rw [GReal.sZ]
  have hk : ∀ k ∈ Finset.range inp.C.n, R.vz (rzL ((List.range inp.C.n).map fun k =>
      (List.range M).map fun i => dcoord inp.C.n w ⟨zSlice inp.C.n u i, δ⟩ k) k) α =
      ∑ i ∈ Finset.range M, R.vx (dcoord inp.C.n w ⟨zSlice inp.C.n u i, δ⟩ k) *
        algebraMap Ck L α ^ i := by
    intro k hk
    have e : rzL ((List.range inp.C.n).map fun k =>
        (List.range M).map fun i => dcoord inp.C.n w ⟨zSlice inp.C.n u i, δ⟩ k) k =
        (List.range M).map fun i => dcoord inp.C.n w ⟨zSlice inp.C.n u i, δ⟩ k := by
      simp [rzL, List.getD_eq_getElem?_getD, Finset.mem_range.1 hk]
    rw [e, R.vz_range _ α (M := M) (by simp)]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [rzGet, List.getD_eq_getElem?_getD, Finset.mem_range.1 hi]
  rw [Finset.sum_congr rfl fun k hk' => by rw [hk k hk', Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_zero, add_zero, mul_left_comm, R.eVal_deriv hw ⟨zSlice inp.C.n u i, δ⟩ hδ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## GI5b-S1 -/

lemma GReal.vz_single (R : GReal inp Ck L) (a : PQ) (α : Ck) : R.vz [a] α = R.vx a := by
  simp [GReal.vz, rzGet]

/-- **GI5b-S1. The evaluation bridge:** with the root term's check, at every root `α` of `R`,
`u(α) ≠ 0` and `ldZ` evaluates to `u(α)′/u(α)` (cf. GI5-S2 `GReal.ldElt_eval`). -/
theorem GReal.ldZ_eval (R : GReal inp Ck L) (c : GCert) (hc : checkCurveG inp c = true)
    (hd : checkDeriv inp.C c.B c.dw = true) {rt : RootTerm} (hp : checkRoot inp.C c rt = true)
    {α : Ck} (hα : α ∈ rootsZ Ck rt.R) :
    R.uValZ c.B c.s rt α ≠ 0 ∧
      R.eValZ c.B (ldZ inp.C.n c rt) α = Differential.logDeriv (R.uValZ c.B c.s rt α) := by
  have : Fact (Irreducible inp.C.toPolyK) := ⟨checkCurveG_irr hc⟩
  have hmax := checkCurveG_max hc
  unfold checkRoot at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hs, hdeg⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hall⟩ := hp
  have hfib := (checkSupp_spec inp.C hs).2.2.1
  set δ := piPow (c.s.fins.map (·.π)) rt.aexp with hδdef
  set δ' := piPow (c.s.fins.map (·.π)) rt.aexp' with hδ'def
  have hne : ∀ p : PQ, tp p ≠ 0 → p ≠ 0 := fun p hp h0 => hp (by rw [h0, CPolynomial.toPoly_zero])
  have hδ : δ ≠ 0 := hne _ (toPoly_piPow_ne_zero hmax c.s.fins hfib rt.aexp)
  have hδ' : δ' ≠ 0 := hne _ (toPoly_piPow_ne_zero hmax c.s.fins hfib rt.aexp')
  have hE : R.vx c.dw.E ≠ 0 := R.vx_ne (checkDeriv_E hd)
  have hvδ := R.vx_ne hδ
  have hvδ' := R.vx_ne hδ'
  have hP : rt.R.natDegree ≠ 0 := by omega
  -- the product check: `u(α)·u⁻¹(α) = δδ'`
  have hprod : R.sZ c.B (prodZ inp.C.n c.mc rt.R rt.u rt.u') α = R.vx δ * R.vx δ' := by
    rw [GReal.sZ, ← mul_one (R.vx δ * R.vx δ'), ← R.sum_one_bL hmax, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := hall k (Finset.mem_range.1 hk)
    rw [beq_iff_eq] at hk'
    rw [hk', R.vz_eq, eval_zP_rzRed _ _ hP _ (R.rMonic_root hα), ← R.vz_eq, R.vz_single,
      R.vx_mul, R.vx_mul]
    ring
  rw [R.sZ_prodZ hmax hP hα] at hprod
  have hU0 : R.sZ c.B rt.u α ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hprod; exact mul_ne_zero hvδ hvδ' hprod.symm
  have hUv : R.uValZ c.B c.s rt α = R.sZ c.B rt.u α / R.vx δ := rfl
  refine ⟨by rw [hUv]; exact div_ne_zero hU0 hvδ, ?_⟩
  -- `u′` by coordinates, one `z`-power at a time
  have hder := R.sZ_dcoords hd rt.u δ hδ α (fun k => rzL_length_le rt.u k)
  rw [GReal.eValZ_eq, ldZ]
  simp only [← hδdef, ← hδ'def]
  rw [R.sZ_prodZ hmax hP hα, show ((List.range inp.C.n).map fun k =>
      (List.range ((rt.u.map List.length).foldl max 0)).map fun i =>
        dcoord inp.C.n c.dw ⟨(List.range inp.C.n).map (fun j => rzGet (rzL rt.u j) i), δ⟩ k) =
      ((List.range inp.C.n).map fun k =>
      (List.range ((rt.u.map List.length).foldl max 0)).map fun i =>
        dcoord inp.C.n c.dw ⟨zSlice inp.C.n rt.u i, δ⟩ k) from rfl, hder, hUv,
    Differential.logDeriv, R.vx_mul, R.vx_mul, R.vx_mul]
  have hu' : R.sZ c.B rt.u' α = R.vx δ * R.vx δ' / R.sZ c.B rt.u α := by
    rw [← hprod]; field_simp
  rw [hu']
  field_simp

end Risch.GCInt
