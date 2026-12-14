import Risch.GC.C4b.Bound

/-!
# ADR 0065 C4b-S3: the system decides whether `∫ r dx` is algebraic

* `coord_eq_of_sum`: coordinates in C1's basis are unique (over `ℚ[x]`);
* `sys_of_deriv`: if `(algPartC us cs)′ = r`, the coefficients satisfy the system;
* **`sysC_iff`** (C4b-S3).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C4b

open Polynomial CompPoly Risch.GC Risch.GCInt Risch.GC.C3 Risch.GC.C4
open scoped Differential Risch Matrix

local notation "tp" => CPolynomial.toPoly

local instance instFactMonicC4bi (C : Curve) : Fact C.toPolyK.Monic := ⟨Risch.GCInt.monic_toPolyK C⟩

variable {C : Curve} [Fact (Irreducible C.toPolyK)] {B : OrderBasis}

local notation "ιA" => algebraMap (Polynomial ℚ) (FF C)

/-- Coordinates in C1's basis are unique over `ℚ[x]`. -/
lemma coord_eq_of_sum {mc : MaxCert} (hmax : Risch.GC.K.BasisFacts C B mc) (P Q : ℕ → ℚ[X])
    (h : ∑ l ∈ Finset.range C.n, ιA (P l) * Risch.GC.K.bE C B l = ∑ l ∈ Finset.range C.n, ιA (Q l) * Risch.GC.K.bE C B l) :
    ∀ l < C.n, P l = Q l := by
  classical
  have hli := (Risch.GC.K.bK hmax).linearIndependent
  have hsum : ∑ l : Fin C.n, (algebraMap ℚ[X] (RatFunc ℚ) (P l - Q l)) • Risch.GC.K.bK hmax l = 0 := by
    simp only [Algebra.smul_def, Risch.GC.K.bK_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
    simp only [← IsScalarTower.algebraMap_apply, Risch.GC.K.bv]
    rw [Fin.sum_univ_eq_sum_range (fun l => ιA (P l) * Risch.GC.K.bE C B l),
      Fin.sum_univ_eq_sum_range (fun l => ιA (Q l) * Risch.GC.K.bE C B l), h, sub_self]
  intro l hl
  have := (Fintype.linearIndependent_iff.1 hli) _ hsum ⟨l, hl⟩
  rw [map_sub, sub_eq_zero] at this
  exact RatFunc.algebraMap_injective ℚ this

/-- **C4b-S3 (the decision).** -/
theorem sysC_iff {mc : MaxCert} {Bi : OrderBasis} {mci : MaxCert} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) (hn : 2 ≤ C.n)
    (hl : C.low.length = C.n) (g : BElt) (hg : g.d ≠ 0) :
    (∃ cs, (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) ↔
      ∃ w : FF C, w′ = BElt.val C B (hermC C B g).r := by
  classical
  have hB : checkMax C B mc = true := by
    have h := hA; unfold Risch.GC.AC.checkAccept at h
    simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1
  have hmaxK : Risch.GC.K.BasisFacts C B mc := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  constructor
  · rintro ⟨cs, hcs⟩; exact ⟨_, sysC_sound hB g hg cs hcs⟩
  rintro ⟨w, hw⟩
  obtain ⟨cs, hlen, rfl⟩ := algPart_of_deriv hA hn hl g hg w hw
  have hD := checkDeriv_derivC hB
  have hE0 : tp (derivC C B).E ≠ 0 := (derivC_E_facts hmaxK).1
  have hV0 : tp (hermC C B g).r.d ≠ 0 := (hermC_V hB g hg).1.ne_zero
  simp only [sysC]
  set r := (hermC C B g).r
  set D := derivC C B
  set us := unkC C.n (kC C.n r δ) δ
  set cols := us.map (Risch.AlgC.M4.P5.colP C.n r.d D)
  set rhs := (List.range C.n).map fun l => D.E * lget r.c l
  set M := Risch.AlgC.M1.linBound cols rhs
  have hcl : cols.length = us.length := List.length_map _
  obtain ⟨-, hinc⟩ := Risch.AlgC.M1.solveF_cases (C.n * M) cols.length (Risch.AlgC.M1.linMat C.n M cols)
    (Risch.AlgC.M1.linVec C.n M rhs)
  rcases hs : Risch.Linear.solveF (C.n * M) cols.length (Risch.AlgC.M1.linMat C.n M cols)
      (Risch.AlgC.M1.linVec C.n M rhs) with x | y
  · exact ⟨_, rfl⟩
  exfalso
  obtain ⟨hyA, hyu⟩ := hinc y hs
  -- the coefficients as functions
  set x' : Fin us.length → ℚ := fun t => cs[t]'(by rw [hlen]; exact t.2)
  have hcs : cs = (List.finRange us.length).map x' := by
    refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_; simp [x']
  set c : Fin cols.length → ℚ := fun t => x' (Fin.cast hcl t)
  -- the coordinate identities from `w′ = r`
  have hid := deriv_algPart hD r.d us (fun ij hij => mem_unkC hij) x'
  rw [← hcs, hw, val_eq hmaxK] at hid
  have hrhs : ιA (tp D.E) * ιA (tp r.d) * ((∑ j : Fin C.n, tp (lget r.c j) • B.elemR C j) * (ιA (tp r.d))⁻¹) =
      ∑ l ∈ Finset.range C.n, ιA (tp D.E * tp (lget r.c l)) * Risch.GC.K.bE C B l := by
    have hinj := FaithfulSMul.algebraMap_injective ℚ[X] (FF C)
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ((map_ne_zero_iff _ hinj).2 hV0), mul_one, Finset.mul_sum,
      ← Fin.sum_univ_eq_sum_range (fun l => ιA (tp D.E * tp (lget r.c l)) * Risch.GC.K.bE C B l)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, ← bE_eq_elemR hmaxK l.2, map_mul]; ring
  rw [hrhs] at hid
  have hco := coord_eq_of_sum hmaxK _ _ hid
  have hsys : (Risch.AlgC.M1.linMat C.n M cols) *ᵥ c = Risch.AlgC.M1.linVec C.n M rhs := by
    have := (Risch.AlgC.M4.P5.sys_iff (F := ℚ) C.n cols rhs c).2 (fun l hl => by
      simp only [Algebra.algebraMap_self, Polynomial.map_id]
      rw [Risch.AlgC.M4.P5.lget_map_range _ _ hl, CPolynomial.toPoly_mul]
      refine Eq.trans ?_ (hco l hl).symm
      refine Fintype.sum_equiv (finCongr hcl) _ _ fun t => ?_
      simp only [c, finCongr_apply, cols]
      rw [List.getD_eq_getElem _ _ (by have := t.2; simp only [cols, List.length_map] at this ⊢; exact this),
        List.getElem_map]
      rfl)
    simpa [Algebra.algebraMap_self] using this
  apply hyu
  rw [← hsys, Matrix.dotProduct_mulVec, hyA, zero_dotProduct]

end Risch.GC.C4b
