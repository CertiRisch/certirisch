import Risch.GC.C4b.Sound

/-!
# ADR 0065 C4b-S2 (the bound), in its signed-off form

Every `w` with `w′ = r` (`r` `hermC`'s remainder, on C1's acceptance basis) is `algPartC` of some coefficient list over
`unkC` (`algPart_of_deriv`), from `antideriv_bound` with `K = kC`.
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4b

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C3 Risch.GC.C4
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC4bb (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

lemma le_foldl_max : ∀ (l : List ℤ) (a : ℤ), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨le_rfl, fun x h => absurd h List.not_mem_nil⟩
  | b :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max a b)
    refine ⟨(le_max_left a b).trans h1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right a x).trans h1
    · exact h2 x hx

/-- `kC` bounds every coordinate. -/
lemma le_kC (n : ℕ) (r : BElt) (δ : List ℤ) {j : ℕ} (hj : j < n) :
    ((lget r.c j).natDegree : ℤ) + δ.getD j 0 - r.d.natDegree + 1 ≤ kC n r δ := by
  have h := (le_foldl_max ((List.range n).map fun j => ((lget r.c j).natDegree : ℤ) + δ.getD j 0) 0).2 _
    (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)
  unfold kC
  have := Int.self_le_toNat ((((List.range n).map fun j => ((lget r.c j).natDegree : ℤ) + δ.getD j 0).foldl max 0)
    - r.d.natDegree + 1)
  omega

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

lemma bE_eq_elemR {mc : MaxCert} (hmax : Risch.GC.K.BasisFacts C B mc) {j : ℕ} (hj : j < C.n) :
    Risch.GC.K.bE C B j = B.elemR C ⟨j, hj⟩ := by
  rw [Risch.GC.KR.elemR_eq_elem]
  exact congrFun (Risch.GC.K.bv_eq_elem hmax) ⟨j, hj⟩

/-- `BElt.val` in `antideriv_bound`'s form. -/
lemma val_eq {mc : MaxCert} (hmax : Risch.GC.K.BasisFacts C B mc) (r : BElt) : BElt.val C B r =
    (∑ j : Fin C.n, tp (lget r.c j) • B.elemR C j) * (ιA (tp r.d))⁻¹ := by
  rw [BElt.val, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def, ← bE_eq_elemR hmax j.2]
  rfl

lemma zip_map_self {α β : Type*} (l : List α) (f : α → β) : l.zip (l.map f) = l.map fun x => (x, f x) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

lemma sum_flatMap' {α β M : Type*} [AddCommMonoid M] (f : α → List β) (g : β → M) :
    ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum
  | [] => rfl
  | a :: l => by rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap' f g l, List.map_cons,
      List.sum_cons]

/-- `algPartC` of coefficients read off polynomials `a_j` of degree `≤ K − δ_j` is `Σ a_j(x) b_j`. -/
lemma algPartC_of_coeffs {mc : MaxCert} (hmax : Risch.GC.K.BasisFacts C B mc) (K : ℕ) (δ : List ℤ)
    (a : Fin C.n → ℚ[X]) (ha : ∀ j : Fin C.n, a j ≠ 0 → ((a j).natDegree : ℤ) + δ.getD j 0 ≤ K) :
    algPartC C B (unkC C.n K δ) ((unkC C.n K δ).map fun ij =>
      if h : ij.2 < C.n then (a ⟨ij.2, h⟩).coeff ij.1 else 0) = ∑ j : Fin C.n, a j • B.elemR C j := by
  classical
  rw [algPartC, zip_map_self, List.map_map, unkC, sum_flatMap', list_sum_range, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.map_map, list_sum_range]
  simp only [Function.comp_apply, dif_pos j.2]
  rw [Algebra.smul_def, ← bE_eq_elemR hmax j.2, ← Finset.sum_mul, ← map_sum]
  congr 2
  by_cases h0 : a j = 0
  · simp [h0]
  have hd := ha j h0
  rw [(a j).as_sum_range' (((K : ℤ) - δ.getD j 0 + 1).toNat) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial]


/-- **C4b-S2 (the bound).** Every `w` with `w′ = r` is in the span of the unknowns. -/
theorem algPart_of_deriv {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) (w : FF C) (hw : w′ = BElt.val C B (hermC C B g).r) :
    ∃ cs : List ℚ, cs.length = (unkC C.n (kC C.n (hermC C B g).r δ) δ).length ∧
      w = algPartC C B (unkC C.n (kC C.n (hermC C B g).r δ) δ) cs := by
  classical
  have hB : checkMax C B mc = true := by
    have h := hA; unfold Risch.GC.AC.checkAccept at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1
  have hmax : Risch.GC.K.BasisFacts C B mc := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  obtain ⟨hVm, hVc⟩ := hermC_V hB g hg
  set r := (hermC C B g).r
  set K := kC C.n r δ
  obtain ⟨a, hwa, hdeg⟩ := antideriv_bound hA hn hl (fun j => tp (lget r.c j)) hVm.ne_zero
    (Polynomial.Separable.squarefree hVc) K
    (fun j _ => by rw [← CPolynomial.natDegree_toPoly, ← CPolynomial.natDegree_toPoly]; exact le_kC C.n r δ j.2)
    (by rw [hw, val_eq hmax])
  refine ⟨(unkC C.n K δ).map fun ij => if h : ij.2 < C.n then (a ⟨ij.2, h⟩).coeff ij.1 else 0, by simp, ?_⟩
  rw [algPartC_of_coeffs hmax K δ a hdeg, hwa]

end Risch.GC.C4b
