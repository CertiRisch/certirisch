import Risch.GC.C4b.Sound
import Risch.GK.C4b.Defs
import Risch.GK.C4.HermLink

/-!
# ADR 0065 GK group 3 (over a field `K`): C4b-S1, a solution of the system is an antiderivative

Ported from `Risch/GC/C4b/Sound.lean` (ADR 0065 §28.49, route R), with a constant field `K` for `ℚ`; same proofs
(`sys_iff` at `F := K`). Reused: `Risch.GC.C4b.mem_unkC`, `Risch.AlgC.M1.solveF_cases` (no field in them), and the
generic twins `Risch.GK.GCInt.{checkDeriv,deriv_bE,deriv_ιA,BElt.val}`, `Risch.GK.C3.{derivC,hermC,checkDeriv_derivC,
derivC_E_facts}`, `Risch.GK.C4.hermC_V`. The ℚ file is unchanged. Its original description follows.

* `col_identity_C`: `E·V·(xⁱ b_j)′ = Σ_l col_{(i,j)}[l]·b_l` for any `checkDeriv`-passing `(E, M)` (P5's `col_identity`
  in `FF C`);
* `deriv_algPart`: `E·V·(Σ_t c_t xⁱᵗ b_jᵗ)′ = Σ_l (Σ_t c_t col_t[l])·b_l`;
* **`sysC_sound`** (C4b-S1).
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.C4b

open Polynomial CompPoly Risch.GC.K Risch.GK.GCInt
open Risch.GK.C3 (derivC hermC checkDeriv_derivC derivC_E_facts)
open Risch.GK.C4 (hermC_V)
open Risch.GC (Curve OrderBasis MaxCert FF lget mget pXK pCK checkMax)
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable [Differential K] [Fact (∀ c : K, c′ = 0)]

local instance instFactMonicC4bs (C : Curve K) : Fact C.toPolyK.Monic := ⟨Risch.GK.GCInt.monic_toPolyK C⟩

variable {C : Curve K} [Fact (Irreducible C.toPolyK)] {B : OrderBasis K}

local notation "ιA" => algebraMap (Polynomial K) (FF C)

/-- **The column identity** for one monomial. -/
theorem col_identity_C {D : (DerivW K)} (hD : checkDeriv C B D = true) (V : (Poly K)) {i j : ℕ} (hj : j < C.n) :
    ιA (tp D.E) * ιA (tp V) * (ιA (X ^ i) * Risch.GC.K.bE C B j)′ =
      ∑ l ∈ Finset.range C.n, ιA (tp (lget (Risch.GK.M4.P5.colP C.n V D (i, j)) l)) * Risch.GC.K.bE C B l := by
  have hcol : ∀ l ∈ Finset.range C.n, ιA (tp (lget (Risch.GK.M4.P5.colP C.n V D (i, j)) l)) =
      ιA (tp V) * ((i : FF C) * ιA X ^ (i - 1) * ιA (tp D.E) * (if l = j then 1 else 0) +
        ιA X ^ i * ιA (tp (mget D.M j l))) := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [Risch.GK.M4.P5.colP, lget, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
      List.getElem_range]
    simp only [CPolynomial.toPoly_mul, CPolynomial.toPoly_add, CPolynomial.toPoly_pow, pCK, pXK, CPolynomial.C_toPoly,
      CPolynomial.X_toPoly, map_mul, map_add, map_pow, apply_ite (fun p : (Poly K) => ιA (tp p)), CPolynomial.toPoly_one,
      CPolynomial.toPoly_zero, map_one, map_zero]
    rw [show (algebraMap K[X] (FF C)) (Polynomial.C (i : K)) = (i : FF C) by
      rw [Polynomial.C_eq_natCast, map_natCast]]
  rw [Finset.sum_congr rfl fun l hl => by rw [hcol l hl]]
  simp only [mul_add, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_range, if_pos hj]
  have hxi : (ιA X ^ i)′ = (i : FF C) * ιA X ^ (i - 1) := by
    rw [Derivation.leibniz_pow, deriv_ιA, Polynomial.derivative_X, map_one, smul_eq_mul, nsmul_eq_mul, mul_one]
  rw [map_pow, Derivation.leibniz, hxi, smul_eq_mul, smul_eq_mul]
  have hd : ιA (tp D.E) * (Risch.GC.K.bE C B j)′ =
      ∑ k ∈ Finset.range C.n, ιA (tp (mget D.M j k)) * Risch.GC.K.bE C B k := deriv_bE hD hj
  have hsum : ∑ l ∈ Finset.range C.n, ιA (tp V) * (ιA X ^ i * ιA (tp (mget D.M j l))) * Risch.GC.K.bE C B l =
      ιA (tp V) * ιA X ^ i * ∑ l ∈ Finset.range C.n, ιA (tp (mget D.M j l)) * Risch.GC.K.bE C B l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [hsum, ← hd]
  ring

/-- `algPartC` as a `Fin`-indexed sum. -/
lemma algPartC_eq (us : List (ℕ × ℕ)) (x : Fin us.length → K) :
    algPartC C B us ((List.finRange us.length).map x) =
      ∑ t : Fin us.length, ιA (Polynomial.C (x t) * X ^ us[t].1) * Risch.GC.K.bE C B us[t].2 := by
  have hz : us.zip ((List.finRange us.length).map x) = (List.finRange us.length).map fun t => (us[t], x t) := by
    refine List.ext_getElem (by simp) fun k h1 h2 => ?_
    simp
  rw [algPartC, hz, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
  rfl

/-- **The summed identity:** `E·V·(algPart)′ = Σ_l (Σ_t c_t col_t[l])·b_l`. -/
theorem deriv_algPart {D : (DerivW K)} (hD : checkDeriv C B D = true) (V : (Poly K)) (us : List (ℕ × ℕ))
    (hus : ∀ ij ∈ us, ij.2 < C.n) (x : Fin us.length → K) :
    ιA (tp D.E) * ιA (tp V) * (algPartC C B us ((List.finRange us.length).map x))′ =
      ∑ l ∈ Finset.range C.n, ιA (∑ t : Fin us.length, Polynomial.C (x t) *
        tp (lget (Risch.GK.M4.P5.colP C.n V D us[t]) l)) * Risch.GC.K.bE C B l := by
  rw [algPartC_eq, map_sum, Finset.mul_sum]
  have hterm : ∀ t : Fin us.length, ιA (tp D.E) * ιA (tp V) *
      (ιA (Polynomial.C (x t) * X ^ us[t].1) * Risch.GC.K.bE C B us[t].2)′ =
      ∑ l ∈ Finset.range C.n, ιA (Polynomial.C (x t)) *
        (ιA (tp (lget (Risch.GK.M4.P5.colP C.n V D us[t]) l)) * Risch.GC.K.bE C B l) := fun t => by
    have hc : (ιA (Polynomial.C (x t)))′ = 0 := by
      rw [deriv_ιA, Polynomial.derivative_C, map_zero]
    rw [show ιA (Polynomial.C (x t) * X ^ us[t].1) = ιA (Polynomial.C (x t)) * ιA (X ^ us[t].1) from
      map_mul ιA _ _, mul_assoc (ιA (Polynomial.C (x t))), Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul,
      ← Finset.mul_sum]
    have := col_identity_C hD V (i := us[t].1) (j := us[t].2) (hus us[t] (List.getElem_mem t.2))
    rw [← this]
    ring
  rw [Finset.sum_congr rfl fun t _ => hterm t, Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul]; ring

/-- **C4b-S1 (soundness).** A solution of `sysC` gives `w′ = r`. -/
theorem sysC_sound {mc : MaxCert K} {δ : List ℤ} (hB : checkMax C B mc = true) (g : (BElt K)) (hg : g.d ≠ 0)
    (cs : List K) (h : (sysC C.n (derivC C B) (hermC C B g).r δ).1 = .sol cs) :
    (algPartC C B (sysC C.n (derivC C B) (hermC C B g).r δ).2 cs)′ = BElt.val C B (hermC C B g).r := by
  classical
  have hmaxK : Risch.GC.K.BasisFacts C B mc := Risch.GC.K.checkMaxAt_basis (Risch.GC.K.checkMaxAt_of_checkMax hB)
  have hD := checkDeriv_derivC hB
  have hE0 : tp (derivC C B).E ≠ 0 := (derivC_E_facts hmaxK).1
  have hV0 : tp (hermC C B g).r.d ≠ 0 := (hermC_V hB g hg).1.ne_zero
  have h2 : (sysC C.n (derivC C B) (hermC C B g).r δ).2 = Risch.GC.C4b.unkC C.n (kC C.n (hermC C B g).r δ) δ := rfl
  rw [h2]
  simp only [sysC] at h
  set r := (hermC C B g).r
  set D := derivC C B
  set us := Risch.GC.C4b.unkC C.n (kC C.n r δ) δ
  set cols := us.map (Risch.GK.M4.P5.colP C.n r.d D)
  set rhs := (List.range C.n).map fun l => D.E * lget r.c l
  set M := Risch.GK.M1.linBound cols rhs
  have hlen : cols.length = us.length := List.length_map _
  obtain ⟨hsol, -⟩ := Risch.AlgC.M1.solveF_cases (C.n * M) cols.length (Risch.GK.M1.linMat C.n M cols)
    (Risch.GK.M1.linVec C.n M rhs)
  rcases hs : Risch.Linear.solveF (C.n * M) cols.length (Risch.GK.M1.linMat C.n M cols)
      (Risch.GK.M1.linVec C.n M rhs) with x | y
  swap
  · exfalso
    rw [hs] at h
    dsimp only at h
    exact absurd h (by simp)
  have hcs : cs = (List.finRange cols.length).map x := by
    rw [hs] at h
    dsimp only at h
    exact (LinW.sol.inj h).symm
  have hAx := hsol x hs
  -- the coordinate identities over K
  have hsys := (Risch.GK.M4.P5.sys_iff (F := K) C.n cols rhs x).1 (by
    simpa [Algebra.algebraMap_self] using hAx)
  simp only [Algebra.algebraMap_self, Polynomial.map_id] at hsys
  -- reindex to `us`
  set x' : Fin us.length → K := fun t => x (Fin.cast hlen.symm t)
  have hcs' : cs = (List.finRange us.length).map x' := by
    rw [hcs]; refine List.ext_getElem (by simp [hlen]) fun k h1 h2 => ?_; simp [x']
  have hid := deriv_algPart hD r.d us (fun ij hij => Risch.GC.C4b.mem_unkC hij) x'
  rw [hcs']
  have hcoord : ∀ l ∈ Finset.range C.n, ∑ t : Fin us.length, Polynomial.C (x' t) *
      tp (lget (Risch.GK.M4.P5.colP C.n r.d D us[t]) l) = tp D.E * tp (lget r.c l) := fun l hl => by
    have := hsys l (Finset.mem_range.1 hl)
    rw [Risch.GC.K.lget_map_range _ (Finset.mem_range.1 hl), CPolynomial.toPoly_mul] at this
    rw [← this]
    refine Fintype.sum_equiv (finCongr hlen.symm) _ _ fun t => ?_
    simp only [x', finCongr_apply, cols]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    rfl
  rw [Finset.sum_congr rfl fun l hl => by rw [hcoord l hl]] at hid
  have hinj := FaithfulSMul.algebraMap_injective K[X] (FF C)
  apply mul_left_cancel₀ (mul_ne_zero ((map_ne_zero_iff _ hinj).2 hE0) ((map_ne_zero_iff _ hinj).2 hV0))
  rw [hid, BElt.val]
  rw [show ιA (tp D.E) * ιA (tp r.d) * ((∑ j ∈ Finset.range C.n, ιA (tp (lget r.c j)) * Risch.GC.K.bE C B j) *
      (ιA (tp r.d))⁻¹) = ιA (tp D.E) * ∑ j ∈ Finset.range C.n, ιA (tp (lget r.c j)) * Risch.GC.K.bE C B j by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ ((map_ne_zero_iff _ hinj).2 hV0), mul_one]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, mul_assoc]

end Risch.GK.C4b
