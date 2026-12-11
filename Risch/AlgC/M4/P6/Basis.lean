import Risch.AlgC.M4.P6.TopSep

/-!
# ADR 0062 P6 (§2.27, A; decision 1): the power basis's facts on P, without Round-2 certificates

P6-D1 `mcPowP C`: the power basis's structure constants on a general `F` (`yⁱ⁺ʲ` reduced mod `F` by `yreduce`),
`one = e₀`; the Round-2 fields are left at their defaults. **`basisFacts_powP`**: `Risch.GC.K.BasisFacts C (powBK n) (mcPowP C)`
for any curve (the order facts and `det ≠ 0`), so `SuppFacts`' finite part needs no `checkMax` (decision 1).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.GC Risch.GC.K CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The unit vector `eₖ` (as a `y`-coordinate list). -/
def unitL (k : ℕ) : List (Poly K) := (List.range (k + 1)).map fun t => if t = k then 1 else 0

/-- **P6-D1.** The power basis's structure constants on `F`. -/
def mcPowP (C : Curve K) : MaxCert K :=
  { (default : MaxCert K) with
    one := [1]
    m := (List.range C.n).map fun i => (List.range C.n).map fun j => yreduce C.n C.low (unitL (i + j)) }

section Facts

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

local notation "ιA" => algebraMap (Polynomial K) (FF C)

lemma lget_unitL (k i : ℕ) : lget (unitL (K := K) k) i = if i = k then 1 else 0 := by
  simp only [lget, unitL, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < k + 1
  · rw [List.getElem?_range hi]; simp
  · rw [List.getElem?_eq_none (by simp; omega)]; simp; omega

lemma yval_unitL (k : ℕ) : Risch.GC.K.yval C (unitL (K := K) k) = yF C ^ k := by
  rw [Risch.GC.K.yval_eq_sum C _ (k + 1) (by simp [unitL]), Finset.sum_eq_single k]
  · simp [lget_unitL]
  · intro b _ hb; simp [lget_unitL, hb]
  · simp

lemma bE_powBK (j : ℕ) (hj : j < C.n) : Risch.GC.K.bE C (powBK C.n) j = yF C ^ j := by
  rw [Risch.GC.K.bE]
  have hrow : (powBK (K := K) C.n).num.getD j [] =
      (List.range C.n).map fun t => if j = t then (1 : Poly K) else 0 := by
    simp [powBK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  have hden : lget (powBK (K := K) C.n).den j = 1 := by
    simp [powBK, lget, List.getD_eq_getElem?_getD, List.getElem?_replicate, hj]
  rw [hrow, hden, CPolynomial.toPoly_one, map_one, inv_one, mul_one,
    Risch.GC.K.yval_eq_sum C _ C.n (by simp), Finset.sum_eq_single j]
  · simp [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  · intro b hb hbj
    simp [lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Finset.mem_range.1 hb),
      Ne.symm hbj]
  · intro h; exact absurd (Finset.mem_range.2 hj) h

/-- **The power basis's facts on P** (decision 1: no Round-2 certificate). -/
theorem basisFacts_powP (hv : C.low.length = C.n) (hn : 2 ≤ C.n) : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C) := by
  refine ⟨⟨⟨hv, hn⟩, fun j hj => ?_, fun j hj => ?_, fun i hi j hj => ?_, ?_⟩, ?_⟩
  · simp [powBK, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
  · simp [powBK, lget, List.getD_eq_getElem?_getD, List.getElem?_replicate, hj]
  · rw [bE_powBK C i hi, bE_powBK C j hj, ← pow_add, ← yval_unitL C (i + j), ← Risch.GC.K.yval_yreduce C hv,
      Risch.GC.K.yval_eq_sum C _ C.n (by simp [yreduce])]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [bE_powBK C k (Finset.mem_range.1 hk)]
    simp [m3, mcPowP, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      List.getElem?_range hj]
  · rw [Finset.sum_eq_single 0]
    · rw [bE_powBK C 0 (by omega)]; simp [mcPowP, lget]
    · intro b hb hb0
      rw [bE_powBK C b (Finset.mem_range.1 hb)]
      rcases b with _ | b
      · exact absurd rfl hb0
      · simp [mcPowP, lget]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro h0
    have h := congrArg CPolynomial.toPoly h0
    rw [Risch.GC.K.toPoly_mdet, CPolynomial.toPoly_zero] at h
    have hI : Risch.GC.K.toMat ((List.range C.n).map fun i => (List.range C.n).map fun j =>
        lget ((powBK (K := K) C.n).num.getD j []) i) C.n = 1 := by
      ext i j
      simp only [Risch.GC.K.toMat, Matrix.of_apply, mget, Matrix.one_apply, lget, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range i.2, List.getElem?_range j.2, powBK]
      by_cases hij : i = j
      · subst hij; simp
      · have : (j : ℕ) ≠ i := fun e => hij (Fin.ext e.symm)
        simp [hij, this]
    rw [hI, Matrix.det_one] at h
    exact one_ne_zero h

end Facts

section Span

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

/-- **The power basis spans the integral closure on P** (`normal_main`; `SuppFacts.span`). -/
theorem span_powP (hv : C.low.length = C.n) (hn : 2 ≤ C.n)
    (hsm : SmoothProjP C.n (C.toPoly.map (mapRingHom (algebraMap K (AlgebraicClosure K))))) :
    OrderBasis.span C (powBK C.n) = Subalgebra.toSubmodule (integralClosure (Polynomial K) (FF C)) := by
  apply le_antisymm
  · rw [OrderBasis.span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [← Risch.GC.K.bv_eq_elem (basisFacts_powP C hv hn)]
    show Risch.GC.K.bE C (powBK C.n) j ∈ integralClosure (Polynomial K) (FF C)
    rw [bE_powBK C j j.2]
    exact Subalgebra.pow_mem _ (Risch.GC.K.isIntegral_yF C) _
  · intro z hz
    obtain ⟨b, hb⟩ := Risch.AlgC.M4.normal_main C hsm ⟨z, hz⟩
    rw [Risch.G5.K.InRK] at hb
    change z = _ at hb
    rw [hb, OrderBasis.span]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hk : yF C ^ (k : ℕ) = OrderBasis.elem C (powBK C.n) k := by
      rw [← Risch.GC.K.bv_eq_elem (basisFacts_powP C hv hn)]; exact (bE_powBK C k k.2).symm
    rw [hk, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

end Span

end Risch.AlgC.M4.P6
