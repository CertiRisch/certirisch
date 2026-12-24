import Risch.GK.M4.P8.RemBlocksP
import Risch.GK.M2.RB.RemNorm
import Risch.Algebraic.Generic.AlgC.M2.RB.PrinKDefs
import Risch.Algebraic.Generic.AlgC.M4.P8.RemValP

/-!
# ADR 0065 GK group 4 (over a field `K`): `remBlocksP`'s value — the lemmas class C's completeness proof uses

Ported from `Risch/AlgC/M4/P8/RemValP.lean` and `RemBlocksValP.lean` (ADR 0065 §28.49, route R): `lget_monoUK_one`,
`lget_cmul_mono`, `dy_yprime` (`D_y·y′ = yDerNumP` in `FF C`), `evZ_C_pC`, `yVal_ldyZ`, `kx_nil`, `yVal_pCoordsZ`,
`yVal_yConstP`, with a constant field `K` for `ℚ` (`FF C`'s derivation needs `K`'s constant derivation, as
`Risch.GK.GCInt.yprime` does; `evZ_C_pC` reads `algebraMap K L q` for the cast); same proofs. The class-P
statements (`ldTrP_val`, `gVal_remBlocksP`, on `ClassP` through P4's `toGP`) are not in the run's closure. Reused
generic twins: `Risch.AlgC.M4.P8.sum_flatMap'`, `Risch.GK.GCInt.{yprime, yval_fy_ne, lget_ldx}`. The ℚ files are
unchanged.
-/

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace Risch.GK.M4.P8

open Polynomial CompPoly Risch.GC Risch.AlgCK Risch.GK.GCInt Risch.AlgC.M4.P6 Risch.GK.M4.P7 Risch.GK.M2
  Risch.GK.M1
open Risch.AlgC.M4.P8 (sum_flatMap')
open scoped Differential

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

lemma lget_monoUK_one (n i a : ℕ) (hi : i < n) :
    lget (Risch.AlgC.M2.monoUK (K := K) n i 0) a = if a = i then 1 else 0 := by
  by_cases ha : a < n
  · simp [Risch.AlgC.M2.monoUK, lget, List.getD_eq_getElem?_getD, List.getElem?_range ha]
  · have : a ≠ i := by omega
    have hn : (List.range n)[a]? = none := List.getElem?_eq_none (by rw [List.length_range]; omega)
    simp [Risch.AlgC.M2.monoUK, lget, List.getD_eq_getElem?_getD, hn, this]

lemma lget_cmul_mono (n : ℕ) (c : MaxCert K) (i j : Fin n) (s : Fin n) :
    lget (cmul c n (Risch.AlgC.M2.monoUK n i 0) (Risch.AlgC.M2.monoUK n j 0)) s = m3 c i j s := by
  rw [cmul, lget, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range s.2, Option.map_some,
    Option.getD_some, sum_flatMap', Risch.GC.list_sum_range]
  simp only [Risch.GC.list_sum_range, lget_monoUK_one _ _ _ i.2, lget_monoUK_one _ _ _ j.2, ite_mul, one_mul,
    zero_mul]
  rw [Finset.sum_eq_single (i : ℕ) (fun a _ ha => by simp [ha]) (fun h => absurd (Finset.mem_range.2 i.2) h)]
  simp only [if_true]
  rw [Finset.sum_eq_single (j : ℕ) (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_range.2 j.2) h)]
  simp

section FFder

variable [Differential K] [Fact (∀ c : K, c′ = 0)]

/-- GI-D6's local instance (as `Risch.GK.GCInt`'s proof files): `FF C` carries Mathlib's derivation on `AdjoinRoot`. -/
local instance instFactMonicRemValP (C : Curve K) : Fact C.toPolyK.Monic := ⟨monic_toPolyK C⟩

/-- **`D_y·y′ = yDerNumP`** in `FF C` (from P7's `valF_ldP`). -/
lemma dy_yprime (C : Curve K) [Fact (Irreducible C.toPolyK)] (hmax : Risch.GC.K.BasisFacts C (powBK C.n) (mcPowP C))
    (hv : C.low.length = C.n) (hn : 2 ≤ C.n) :
    algebraMap (Polynomial K) (FF C) (tp (invDenP C (fyP C))) * (yF C)′ =
      Risch.GC.K.vecL (powBK C.n) C (yDerNumP C) := by
  have hn1 : 1 ≤ C.n := by omega
  have hn0 : 0 < C.n := by omega
  have hFy : Risch.GC.K.yval C (fyP C) = Risch.GC.K.vecL (powBK C.n) C (fyP C) :=
    yval_eq_vecL hn1 _ fun i hi => lget_ldy_ge _ _ (by rw [length_fL hv]; omega)
  have hFx : Risch.GC.K.yval C (fxP C) = Risch.GC.K.vecL (powBK C.n) C (fxP C) := by
    refine yval_eq_vecL hn1 _ fun i hi => ?_
    rcases eq_or_lt_of_le hi with h | h
    · rw [fxP, lget_ldx, ← h, lget_fL_n hv]
      exact CPolynomial.toPoly_injective (by rw [CPolynomial.derivative_toPoly, CPolynomial.toPoly_one,
        Polynomial.derivative_one, CPolynomial.toPoly_zero])
    · exact lget_ldx_ge _ _ (by rw [length_fL hv]; omega)
  have hFy0 : Risch.GC.K.vecL (powBK C.n) C (fyP C) ≠ 0 := hFy ▸ yval_fy_ne hv hn
  have hWy := vecL_mul_invNum hmax hn0 (fyP C)
  have h := yprime (C := C) hv
  rw [show ldy (fL C) = fyP C from rfl, show ldx (fL C) = fxP C from rfl, hFy, hFx] at h
  rw [yDerNumP, vecL_neg, Risch.GC.K.vecL_cmul hmax]
  apply mul_left_cancel₀ hFy0
  rw [← hWy]
  linear_combination (Risch.GC.K.vecL (powBK C.n) C (fyP C) * Risch.GC.K.vecL (powBK C.n) C (invNumP C (fyP C))) * h

end FFder

section Real

variable {inp : AlgInputK K} {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [Algebra K Ck] [Field L]
  [Differential L] [Algebra K L] [Algebra Ck L] [IsScalarTower K Ck L] [CharZero L]

lemma evZ_C_pC (R : AlgRealK inp Ck L) (ρ : Ck) (q : K) : evZ R ρ (CPolynomial.C (pCK q)) = algebraMap K L q := by
  rw [evZ_C]
  simp [AlgRealK.vx, pCK, CPolynomial.C_toPoly]

/-- `∂_y` in `yVal`: `Σₖ X_k·k·y^{k−1}`. -/
lemma yVal_ldyZ (R : AlgRealK inp Ck L) (ρ : Ck) {n : ℕ} (X : Fin n → ZQ K) :
    yVal R ρ (ldyZ n X) = ∑ k : Fin n, evZ R ρ (X k) * ((k : ℕ) * R.y ^ ((k : ℕ) - 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [yVal]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [yVal, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hlast : ldyZ (m + 1) X (Fin.last m) = 0 := by simp [ldyZ]
  rw [hlast, map_zero, zero_mul, add_zero]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (Fin.castSucc k : ℕ) + 1 < m + 1 := by simp
  rw [ldyZ, dif_pos hk, map_mul, evZ_C_pC]
  simp only [Fin.coe_castSucc, Fin.val_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  have : (⟨(k : ℕ) + 1, hk⟩ : Fin (m + 1)) = k.succ := Fin.ext (by simp)
  rw [this]
  push_cast
  ring

lemma kx_nil (R : AlgRealK inp Ck L) (ρ : Ck) : R.kx ρ [] = 0 := by simp [AlgRealK.kx]

/-- An `AElt`'s numerator on `n` coordinates. -/
lemma yVal_pCoordsZ (R : AlgRealK inp Ck L) (ρ : Ck) (rows : List (List (Poly K))) (hlen : rows.length ≤ inp.C.n) :
    yVal R ρ (pCoordsZ inp.C.n rows) = ∑ i ∈ Finset.range rows.length, R.kx ρ (rows.getD i []) * R.y ^ i := by
  rw [yVal]
  simp only [pCoordsZ]
  rw [Fin.sum_univ_eq_sum_range (fun i => evZ R ρ (zqOf (rows.getD i []))  * R.y ^ i)]
  · symm
    refine Finset.sum_subset (Finset.range_subset_range.2 hlen) (fun i hi hni => ?_) |>.trans ?_
    · rw [List.getD_eq_default _ _ (by simpa using hni), kx_nil, zero_mul]
    · exact Finset.sum_congr rfl fun i _ => by rw [evZ_zqOf]

lemma yVal_yConstP (R : AlgRealK inp Ck L) (ρ : Ck) (hn : 0 < inp.C.n) (D : ZQ K) :
    yVal R ρ (yConst inp.C.n D) = evZ R ρ D := by
  rw [yVal, Finset.sum_eq_single ⟨0, hn⟩]
  · simp [yConst]
  · intro r _ hr
    rw [yConst, if_neg (fun h => hr (Fin.ext h)), map_zero, zero_mul]
  · simp

end Real

end Risch.GK.M4.P8
