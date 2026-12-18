import Risch.GC.C6c.PrinGen

/-!
# ADR 0065 C6c-2, toward S6: `invOfC` finds the inverse

P6's `invOfP_some` on `B`, `mc` and the unknowns `unkC`: if `δ′·a⁻¹` has coordinates of weight `≤ M′`, the
linear system `invOfC` solves (the product's coordinates, coefficient by coefficient up to their largest degree) is
consistent, and any solution gives `u·u′ = δ·δ′` coordinatewise.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GC.C6c

open CompPoly Risch Risch.GC Polynomial Matrix
open Risch.AlgC.M2 (combUK monoUK extVK)

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [PerfectField K]
  {C : Curve K} [Fact (Irreducible C.toPolyK)] [Algebra.IsSeparable (RatFunc K) (FF C)]
  {B : OrderBasis K} {mc : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma tp_prodCoords_combUK (hmax : Risch.GC.K.BasisFacts C B mc) (u : List (Poly K)) (us : List (ℕ × ℕ)) (x : ℕ → K)
    (i : ℕ) (hi : i < C.n) :
    tp (lget (prodCoords C.n mc u (combUK C.n us x)) i) = ∑ c ∈ Finset.range us.length,
      Polynomial.C (x c) * tp (lget (prodCoords C.n mc u
        (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) i) := by
  set L : List (Poly K) := (List.range C.n).map fun k => ∑ c ∈ Finset.range us.length,
    pCK (x c) * lget (prodCoords C.n mc u (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) k with hL
  have hLk : ∀ k < C.n, lget L k = ∑ c ∈ Finset.range us.length,
      pCK (x c) * lget (prodCoords C.n mc u (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) k := fun k hk => by
    rw [hL, lget, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  have hvL : Risch.GC.K.vecL B C L = ∑ c ∈ Finset.range us.length, ιA (Polynomial.C (x c)) *
      Risch.GC.K.vecL B C (prodCoords C.n mc u (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2)) := by
    simp only [Risch.GC.K.vecL, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hLk k k.2, tp_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [CPolynomial.toPoly_mul, tp_pCK, mul_smul, Algebra.smul_def (Polynomial.C (x c))]
  have hv : Risch.GC.K.vecL B C (prodCoords C.n mc u (combUK C.n us x)) = Risch.GC.K.vecL B C L := by
    rw [show prodCoords C.n mc u (combUK C.n us x) = cmul mc C.n u (combUK C.n us x) from rfl,
      Risch.GC.K.vecL_cmul hmax, vecL_combUK_B C B C.n rfl us x, Finset.mul_sum, hvL]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [show prodCoords C.n mc u (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) =
      cmul mc C.n u (monoUK C.n (us.getD c (0, 0)).1 (us.getD c (0, 0)).2) from rfl, Risch.GC.K.vecL_cmul hmax]
    ring
  rw [Risch.GC.K.lget_eq_of_vecL_eq hmax hv i hi, hLk i hi, tp_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [CPolynomial.toPoly_mul, tp_pCK]

/-- **`invOfC` succeeds** when the inverse has coordinates within the bounds. -/
theorem invOfC_some (hmax : Risch.GC.K.BasisFacts C B mc) (u : List (Poly K)) (δ δ' : Poly K) (M' : ℕ)
    (δs : List ℤ) (u0 : List (Poly K))
    (hdeg : ∀ k < C.n, lget u0 k ≠ 0 → ((lget u0 k).natDegree : ℤ) + δs.getD k 0 ≤ M')
    (hprod : Risch.GC.K.vecL B C u * Risch.GC.K.vecL B C u0 = ιA (tp (δ * δ'))) :
    ∃ u', invOfC C mc u δ δ' (unkC C.n M' δs) = some u' ∧ u'.length = C.n ∧
      ∀ i < C.n, lget (prodCoords C.n mc u u') i = lget (lscale (δ * δ') mc.one) i := by
  unfold invOfC
  dsimp only
  set us' := unkC C.n M' δs with hus'
  set Ps : List (List (Poly K)) := us'.map fun c => prodCoords C.n mc u (monoUK C.n c.1 c.2) with hPs
  set rhs := lscale (δ * δ') mc.one with hrhs
  set D2 := max (Ps.foldl (fun a P => max a (Risch.AlgC.M2.maxDegK P)) 0) (Risch.AlgC.M2.maxDegK rhs) with hD2
  have hPsc : ∀ c < us'.length, Ps.getD c [] =
      prodCoords C.n mc u (monoUK C.n (us'.getD c (0, 0)).1 (us'.getD c (0, 0)).2) := fun c hc => by
    rw [hPs, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getD_eq_getElem _ _ hc]
  have hlin : ∀ (x : ℕ → K) (i : ℕ), i < C.n → tp (lget (prodCoords C.n mc u (combUK C.n us' x)) i) =
      ∑ c ∈ Finset.range us'.length, Polynomial.C (x c) * tp (lget (Ps.getD c []) i) := fun x i hi => by
    rw [tp_prodCoords_combUK hmax u us' x i hi]
    exact Finset.sum_congr rfl fun c hc => by rw [hPsc c (Finset.mem_range.1 hc)]
  have hdegP : ∀ (x : ℕ → K) (i : ℕ), i < C.n →
      (tp (lget (prodCoords C.n mc u (combUK C.n us' x)) i)).natDegree ≤ D2 := fun x i hi => by
    rw [hlin x i hi]
    refine natDegree_sum_le_of_forall_le _ _ fun c hc => (natDegree_C_mul_le _ _).trans ?_
    rw [← CPolynomial.natDegree_toPoly]
    refine (Risch.AlgC.M4.P6.natDegree_lget_le_maxDegKP _ i).trans (le_trans ?_ (le_max_left _ _))
    by_cases hcl : c < Ps.length
    · rw [List.getD_eq_getElem _ _ hcl]
      exact (Risch.AlgC.M1.le_foldl_max' Ps Risch.AlgC.M2.maxDegK 0).2 _ (List.getElem_mem hcl)
    · rw [List.getD_eq_default _ _ (by omega)]
      simp [Risch.AlgC.M2.maxDegK]
  have hdegR : ∀ i, (tp (lget rhs i)).natDegree ≤ D2 := fun i => by
    rw [← CPolynomial.natDegree_toPoly]
    exact (Risch.AlgC.M4.P6.natDegree_lget_le_maxDegKP _ i).trans (le_max_right _ _)
  set x0 : ℕ → K := fun c => (tp (lget u0 (us'.getD c (0, 0)).1)).coeff (us'.getD c (0, 0)).2 with hx0
  have hrep := combUK_coeffsC (n := C.n) (M := M') (δs' := δs) u0 hdeg
  have hsol : ∀ i < C.n, tp (lget (prodCoords C.n mc u (combUK C.n us' x0)) i) = tp (lget rhs i) := by
    intro i hi
    have hv : Risch.GC.K.vecL B C (prodCoords C.n mc u (combUK C.n us' x0)) = Risch.GC.K.vecL B C rhs := by
      rw [show prodCoords C.n mc u _ = cmul mc C.n u _ from rfl, Risch.GC.K.vecL_cmul hmax, hrhs,
        Risch.GC.K.vecL_lscale, Risch.GC.K.vecL_one hmax, mul_one, ← hprod]
      congr 1
      simp only [Risch.GC.K.vecL]
      exact Finset.sum_congr rfl fun k _ => by rw [hrep k k.2]
    rw [Risch.GC.K.lget_eq_of_vecL_eq hmax hv i hi]
  set rows := C.n * (D2 + 1) with hrows
  have hrow : ∀ r : ℕ, r < rows → r / (D2 + 1) < C.n := fun r hr => by
    rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]; exact hr
  have hA : ∀ (x : Fin us'.length → K) (r : Fin rows),
      ((fun (r : Fin rows) (c : Fin us'.length) => (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1)) :
        Matrix (Fin rows) (Fin us'.length) K) *ᵥ x) r =
      (tp (lget (prodCoords C.n mc u (combUK C.n us' (extVK x))) (r / (D2 + 1)))).coeff (r % (D2 + 1)) := by
    intro x r
    rw [hlin _ _ (hrow r r.2), finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
    simp only [Matrix.mulVec, dotProduct, coeff_C_mul, extVK, Fin.is_lt, dite_true, Fin.eta,
      CPolynomial.coeff_toPoly]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hX0 : ((fun (r : Fin rows) (c : Fin us'.length) => (lget (Ps.getD c []) (r / (D2 + 1))).coeff (r % (D2 + 1)) :
        Matrix (Fin rows) (Fin us'.length) K) *ᵥ fun c => x0 c) =
      fun r : Fin rows => (lget rhs (r / (D2 + 1))).coeff (r % (D2 + 1)) := by
    funext r
    rw [hA, CPolynomial.coeff_toPoly, Risch.AlgC.M2.combUK_congr C.n us' _ x0 fun c hc => by simp [extVK, hc],
      hsol _ (hrow r r.2)]
  split
  · rename_i y hy
    exfalso
    obtain ⟨hyA, hyb⟩ := (Risch.AlgC.M1.solveF_cases _ _ _ _).2 y hy
    apply hyb
    rw [← hX0]
    refine (Matrix.dotProduct_mulVec _ _ _).trans ?_
    refine (congrArg (· ⬝ᵥ (fun c : Fin us'.length => x0 c)) hyA).trans ?_
    exact zero_dotProduct _
  · rename_i x hx
    have hspec := (Risch.AlgC.M1.solveF_cases _ _ _ _).1 x hx
    refine ⟨_, rfl, Risch.AlgC.M2.length_combUK _ _ _, fun i hi => Risch.AlgC.M4.P6.tp_injectiveP ?_⟩
    ext t
    by_cases ht : t ≤ D2
    · have hr : i * (D2 + 1) + t < rows := by rw [hrows]; nlinarith
      have h1 := congrFun hspec ⟨i * (D2 + 1) + t, hr⟩
      rw [hA] at h1
      rw [CPolynomial.coeff_toPoly] at h1
      have hdiv : (i * (D2 + 1) + t) / (D2 + 1) = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : (i * (D2 + 1) + t) % (D2 + 1) = t := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      simp only [hdiv, hmod] at h1
      exact h1
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegP _ i hi) (by omega)),
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdegR i) (by omega))]

end Risch.GC.C6c
