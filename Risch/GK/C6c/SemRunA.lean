import Risch.GK.C6c.SemReal
import Risch.GK.C4b.S23
import Risch.GK.C4b.Sound
import Risch.GK.C3.HermCTot

/-!
# ADR 0065 GK group 5 (over a constant field `K`): C6c-1's S1–S3 for the residue-free tail

Ported from `Risch/GC/C6c/RunA.lean` (ADR 0065 §28.49–§28.52, route R), over `K`, for GK's `residueFreeC`
(`Risch/GK/C6c/Tail.lean`); same proofs with the generic twins (`Risch.GK.GCInt.herm_sound`, `Risch.GK.C3.checkHerm_hermC`,
`Risch.GK.C4b.{sysC_sound,sysC_iff}`). Internal, unsigned. The ℚ file is unchanged.

* `gC_valK`: under `checkMax`, `gC` is the integrand `gFK`;
* `aeltVal0_aeltOfBK`, `val_antiCoordsCK`: the answer's `v` is `h + algPartC us cs`;
* `residueFreeC_derivK` (S2), `residueFreeC_completeK` (S3).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Risch.GK.C6c

open CompPoly Risch Risch.GC Risch.AlgCK Risch.GK.GCInt
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K] [ClassCBase K] [PresComplete K]

local instance instFactMonicSRA (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

lemma yCoordsC_eqK (n : ℕ) (B : OrderBasis K) : yCoordsC n B = C2.ycoordsB B n := rfl

section Val

variable {C : Curve K} [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- `BElt.val` through `vecL`. -/
lemma val_eq_vecLK (B : OrderBasis K) (e : BElt K) :
    BElt.val C B e = Risch.GC.K.vecL B C e.c * (ιA (tp e.d))⁻¹ := by
  rw [BElt.val, Risch.GC.K.vecL, ← Fin.sum_univ_eq_sum_range (fun j => ιA (tp (lget e.c j)) * Risch.GC.K.bE C B j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.smul_def]
  rfl

end Val

/-- **C6c-1-S1 over `K`.** Under `checkMax`, `gC` is the integrand. -/
theorem gC_valK (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hB : checkMax inp.C B mc = true) :
    BElt.val inp.C B (gC inp B mc) = gFK inp := by
  have hmax : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hv := hmax.order.valid
  have hl : inp.C.low.length = inp.C.n := hv.1
  rw [val_eq_vecLK, gFK, div_eq_mul_inv]
  congr 1
  rw [gC, C2.vecL_toB hmax]
  have hy : C2.thetaF hmax (yCoordsC inp.C.n B) = Risch.GC.yF inp.C := by
    rw [yCoordsC_eqK, ← C2.vecL_ycoordsB hB hmax]; rfl
  rw [hy, ← Risch.GC.K.yval_eq_sum _ _ _ (by rw [Risch.GK.M4.P3.length_yreduce]), Risch.GC.K.yval_yreduce _ hl,
    Risch.GC.K.yval_eq_sum _ _ _ le_rfl]
  rfl

/-- `rowAt0K` reads an `aeltPoly` back. -/
lemma rowAt0K_aeltPoly (p : Poly K) : rowAt0K (Risch.GK.M1.aeltPoly p) = tp p := by
  rw [rowAt0K, Risch.GK.M1.aeltPoly, List.length_map, List.length_range,
    (tp p).as_sum_range' (p.natDegree + 1) (by rw [← CPolynomial.natDegree_toPoly]; omega)]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hj),
    Option.map_some, Option.getD_some, pCK, CPolynomial.C_toPoly, Polynomial.eval_C, CPolynomial.coeff_toPoly,
    Polynomial.C_mul_X_pow_eq_monomial]

section Anti

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- `aeltOfB` read at `z = 0` is the `BElt`'s value. -/
lemma aeltVal0_aeltOfBK (hmax : Risch.GC.K.BasisFacts C B mc) (e : BElt K) (he : e.d ≠ 0) :
    aeltVal0K C (aeltOfB C.n B e) = BElt.val C B e ∧ rowAt0K (aeltOfB C.n B e).den ≠ 0 := by
  have hD : tp (denExcept B C.n C.n) ≠ 0 := Risch.GC.K.toPoly_denAll_ne_zero hmax
  have he' : tp e.d ≠ 0 := Risch.Poly.toPoly_ne_zero he
  have hden : (aeltOfB C.n B e).den = Risch.GK.M1.aeltPoly (e.d * denExcept B C.n C.n) := rfl
  have hnum : (aeltOfB C.n B e).num = (List.range C.n).map fun k =>
      Risch.GK.M1.aeltPoly (lget (numPolyL B C.n e.c) k) := rfl
  have hden0 : rowAt0K (aeltOfB C.n B e).den = tp e.d * tp (denExcept B C.n C.n) := by
    rw [hden, rowAt0K_aeltPoly, CPolynomial.toPoly_mul]
  refine ⟨?_, by rw [hden0]; exact mul_ne_zero he' hD⟩
  have hinj := FaithfulSMul.algebraMap_injective (Polynomial K) (FF C)
  have hd1 : ιA (tp e.d) ≠ 0 := (map_ne_zero_iff _ hinj).2 he'
  have hd2 : ιA (tp (denExcept B C.n C.n)) ≠ 0 := (map_ne_zero_iff _ hinj).2 hD
  rw [aeltVal0K, hden0, hnum, List.length_map, List.length_range, val_eq_vecLK]
  have hs : ∑ i ∈ Finset.range C.n, ιA (rowAt0K (((List.range C.n).map fun k =>
      Risch.GK.M1.aeltPoly (lget (numPolyL B C.n e.c) k)).getD i [])) * Risch.GC.yF C ^ i =
      Risch.GC.K.yval C (numPolyL B C.n e.c) := by
    rw [Risch.GC.K.yval_eq_sum C _ C.n (Risch.GC.K.length_numPolyL hmax _)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hi),
      Option.map_some, Option.getD_some, rowAt0K_aeltPoly]
  rw [hs, ← Risch.GC.K.vecL_mul_den hmax, map_mul]
  field_simp

/-- A zipped sum as a sum over the first list's indices (missing coefficients read as `0`). -/
lemma zip_sum_eqK {M : Type*} [AddCommMonoid M] (f : ℕ × ℕ → K → M) (hf : ∀ u, f u 0 = 0) :
    ∀ (us : List (ℕ × ℕ)) (cs : List K),
      ((us.zip cs).map fun p => f p.1 p.2).sum =
        ∑ t ∈ Finset.range us.length, f (us.getD t (0, 0)) (cs.getD t 0)
  | [], _ => by simp
  | u :: us, [] => by simp [hf]
  | u :: us, c :: cs => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, zip_sum_eqK f hf us cs, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]

/-- `antiCoordsC`'s value: `h + Σₜ cₜ xⁱᵗ B_{jₜ}` (C4b's `algPartC`). -/
lemma val_antiCoordsCK (h : BElt K) (hh : h.d ≠ 0) (us : List (ℕ × ℕ)) (cs : List K)
    (hus : ∀ ij ∈ us, ij.2 < C.n) :
    BElt.val C B (antiCoordsC C.n h us cs) = BElt.val C B h + Risch.GK.C4b.algPartC C B us cs := by
  classical
  have hinj := FaithfulSMul.algebraMap_injective (Polynomial K) (FF C)
  have hd1 : ιA (tp h.d) ≠ 0 := (map_ne_zero_iff _ hinj).2 (Risch.Poly.toPoly_ne_zero hh)
  set L := us.length
  set T : ℕ → ℕ → Polynomial K := fun t k =>
    if (us.getD t (0, 0)).2 = k then Polynomial.C (cs.getD t 0) * Polynomial.X ^ (us.getD t (0, 0)).1 else 0
  have hS : ∀ k, tp ((List.range L).map fun t => if (us.getD t (0, 0)).2 = k then
      pCK (cs.getD t 0) * pXK ^ (us.getD t (0, 0)).1 else 0).sum = ∑ t ∈ Finset.range L, T t k := fun k => by
    rw [Risch.GC.toPoly_list_sum, List.map_map, Risch.GC.list_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Function.comp_apply, T]
    split_ifs
    · rw [CPolynomial.toPoly_mul, CPolynomial.toPoly_pow, pCK, pXK, CPolynomial.C_toPoly, CPolynomial.X_toPoly]
    · exact CPolynomial.toPoly_zero
  have hc : ∀ k ∈ Finset.range C.n, ιA (tp (lget (antiCoordsC C.n h us cs).c k)) * Risch.GC.K.bE C B k =
      ιA (tp (lget h.c k)) * Risch.GC.K.bE C B k +
        ιA (tp h.d) * ∑ t ∈ Finset.range L, ιA (T t k) * Risch.GC.K.bE C B k := by
    intro k hk
    rw [antiCoordsC, lget, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (Finset.mem_range.1 hk), Option.map_some, Option.getD_some, CPolynomial.toPoly_add,
      CPolynomial.toPoly_mul, hS, map_add, map_mul, map_sum, add_mul, mul_assoc, Finset.sum_mul]
  have hval : BElt.val C B (antiCoordsC C.n h us cs) =
      (∑ k ∈ Finset.range C.n, ιA (tp (lget (antiCoordsC C.n h us cs).c k)) * Risch.GC.K.bE C B k) *
        (ιA (tp h.d))⁻¹ := rfl
  rw [hval, Finset.sum_congr rfl hc, Finset.sum_add_distrib, add_mul, ← Finset.mul_sum, mul_comm (ιA (tp h.d)),
    mul_assoc, mul_inv_cancel₀ hd1, mul_one]
  congr 1
  rw [Finset.sum_comm, Risch.GK.C4b.algPartC]
  rw [show ((us.zip cs).map fun x : (ℕ × ℕ) × K => match x with
      | (ij, c) => algebraMap (Polynomial K) (FF C) (Polynomial.C c * Polynomial.X ^ ij.1) * Risch.GC.K.bE C B ij.2) =
      ((us.zip cs).map fun p => (fun (ij : ℕ × ℕ) (c : K) =>
        algebraMap (Polynomial K) (FF C) (Polynomial.C c * Polynomial.X ^ ij.1) * Risch.GC.K.bE C B ij.2) p.1 p.2)
      from rfl]
  rw [zip_sum_eqK (fun (ij : ℕ × ℕ) (c : K) =>
    algebraMap (Polynomial K) (FF C) (Polynomial.C c * Polynomial.X ^ ij.1) * Risch.GC.K.bE C B ij.2)
    (fun u => by simp)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have hj : (us.getD t (0, 0)).2 < C.n := by
    apply hus
    rw [List.getD_eq_getElem _ _ (Finset.mem_range.1 ht)]
    exact List.getElem_mem _
  simp only [T, apply_ite ιA, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq (Finset.range C.n) (us.getD t (0, 0)).2, ite_eq_left (Finset.mem_range.2 hj)]

end Anti

/-- `checkAccept` gives `checkMax`. -/
lemma checkMax_of_acceptK {C : Curve K} {B : OrderBasis K} {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K}
    {δ : List ℤ} (hA : AC.checkAccept C B mc Bi mci δ = true) : checkMax C B mc = true := by
  have h := hA; unfold Risch.GC.AC.checkAccept at h
  simp only [Bool.and_eq_true] at h; exact h.1.1.1.1.1.1.1.1

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

/-- `hermC`'s `h.d` is nonzero. -/
lemma hermC_hd_neK {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K} {mc : MaxCert K}
    (hB : checkMax C B mc = true) (g : BElt K) (hg : g.d ≠ 0) : (Risch.GK.C3.hermC C B g).h.d ≠ 0 := by
  have hh := Risch.GK.C3.checkHerm_hermC hB g hg
  simp only [checkHerm, Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
  exact hh.1.1.1.2

/-- **C6c-1-S2 over `K`** (soundness, algebraic). An `integral` answer of the residue-free branch has no blocks, and
its `v` differentiates to the integrand in `FF C`. -/
theorem residueFreeC_derivK (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hd : inp.den ≠ 0) (a : AlgAntider2K K) (h : residueFreeC inp B mc δ = .integral a) :
    a.blocks = [] ∧ rowAt0K a.v.den ≠ 0 ∧ (aeltVal0K inp.C a.v)′ = gFK inp := by
  have hB := checkMax_of_acceptK hA
  have hmax : Risch.GC.K.BasisFacts inp.C B mc :=
    Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hg : (gC inp B mc).d ≠ 0 := hd
  obtain ⟨hval, -⟩ := herm_sound (Risch.GK.C3.checkHerm_hermC hB (gC inp B mc) hg)
  have hhd := hermC_hd_neK hB (gC inp B mc) hg
  unfold residueFreeC at h
  dsimp only at h
  rcases hs : Risch.GK.C4b.sysC inp.C.n (Risch.GK.C3.derivC inp.C B) (Risch.GK.C3.hermC inp.C B (gC inp B mc)).r δ
    with ⟨w, us⟩
  rw [hs] at h
  cases w with
  | incons lam => exact absurd h (by simp)
  | sol cs =>
    dsimp only at h
    cases h
    have hsol := Risch.GK.C4b.sysC_sound hB (gC inp B mc) hg cs (by rw [hs])
    rw [hs] at hsol
    have hus : us = Risch.GC.C4b.unkC inp.C.n
        (Risch.GK.C4b.kC inp.C.n (Risch.GK.C3.hermC inp.C B (gC inp B mc)).r δ) δ := by
      have := congrArg Prod.snd hs
      exact this.symm
    have hmem : ∀ ij ∈ us, ij.2 < inp.C.n := fun ij hij => Risch.GC.C4b.mem_unkC (hus ▸ hij)
    have hae := aeltVal0_aeltOfBK hmax (antiCoordsC inp.C.n (Risch.GK.C3.hermC inp.C B (gC inp B mc)).h us cs) hhd
    refine ⟨rfl, hae.2, ?_⟩
    rw [hae.1, val_antiCoordsCK _ hhd us cs hmem, Derivation.map_add, hsol, ← hval, gC_valK inp hB]

/-- **C6c-1-S3 over `K`**: the branch answers `integral` exactly when the Hermite remainder of `gC` has an
antiderivative in `FF C`. -/
theorem residueFreeC_completeK (inp : AlgInputK K) [Fact (Irreducible inp.C.toPolyK)] {B : OrderBasis K}
    {mc : MaxCert K} {Bi : OrderBasis K} {mci : MaxCert K} {δ : List ℤ}
    (hA : AC.checkAccept inp.C B mc Bi mci δ = true)
    (hn : 2 ≤ inp.C.n) (hl : inp.C.low.length = inp.C.n) (hd : inp.den ≠ 0) :
    (∃ a, residueFreeC inp B mc δ = .integral a) ↔
      ∃ w : FF inp.C, w′ = BElt.val inp.C B (Risch.GK.C3.hermC inp.C B (gC inp B mc)).r := by
  rw [← Risch.GK.C4b.sysC_iff hA hn hl (gC inp B mc) hd]
  unfold residueFreeC
  dsimp only
  rcases hs : Risch.GK.C4b.sysC inp.C.n (Risch.GK.C3.derivC inp.C B) (Risch.GK.C3.hermC inp.C B (gC inp B mc)).r δ
    with ⟨w, us⟩
  cases w with
  | incons lam => simp
  | sol cs => simp

end Risch.GK.C6c
