import Risch.AlgC.M4.P5.Lin
import Risch.GK.M1.Lin
import Risch.GK.GCInt.Defs

/-!
# ADR 0065 GK group 3 (over a field `K`): P5's columns and the system's coordinate identities

Ported from `Risch/AlgC/M4/P5/Lin.lean` (ADR 0065 §28.49, route R): `colP`, `coeff_tp_map`, `sys_iff` (the declarations
C4b's `sysC` and its proofs use that are specific to `ℚ`), with a constant field `K` for `ℚ`; same bodies and proofs,
`sys_iff` over any `K`-algebra field `F`. Reused generic twins: `Risch.GK.M1.{linBound,linMat,linVec,lget_natDegree_lt}`,
`Risch.GK.GCInt.DerivW`. The ℚ file is unchanged. Its original description follows.

- `colP`: the coordinates of `E·V·(xⁱyʲ)′ = V·(i·xⁱ⁻¹·E·yʲ + xⁱ·Σₗ Mⱼₗ yˡ)` (`derivP`'s `E`, `M`).
- `sys_iff`: over any field of characteristic `0`, the mapped system holds iff the coordinate identities hold.
-/

set_option autoImplicit false

open Polynomial Matrix

namespace Risch.GK.M4.P5

open CompPoly Risch.GC Risch.GK.GCInt Risch.GK.M1

local notation "tp" => CompPoly.CPolynomial.toPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The coordinates of `E·V·(xⁱyʲ)′`. -/
def colP (n : ℕ) (V : (Poly K)) (D : (DerivW K)) (ij : ℕ × ℕ) : List (Poly K) :=
  (List.range n).map fun l =>
    V * (pCK (ij.1 : K) * pXK ^ (ij.1 - 1) * D.E * (if l = ij.2 then 1 else 0) + pXK ^ ij.1 * mget D.M ij.2 l)

section Sys

variable {F : Type} [Field F] [Algebra K F]

theorem coeff_tp_map (p : (Poly K)) (m : ℕ) : ((tp p).map (algebraMap K F)).coeff m = algebraMap K F (p.coeff m) := by
  rw [coeff_map, CPolynomial.toPoly_coeff]

/-- **The system and the coordinate identities.** -/
theorem sys_iff (n : ℕ) (cols : List (List (Poly K))) (rhs : List (Poly K)) (x : Fin cols.length → F) :
    ((linMat n (linBound cols rhs) cols).map (algebraMap K F) *ᵥ x =
        fun r => algebraMap K F (linVec n (linBound cols rhs) rhs r)) ↔
      ∀ l < n, ∑ j, Polynomial.C (x j) * (tp (lget (cols.getD j []) l)).map (algebraMap K F) =
        (tp (lget rhs l)).map (algebraMap K F) := by
  set M := linBound cols rhs
  have hdeg : ∀ (u : List (Poly K)), (u ∈ cols ∨ u = rhs) → ∀ l m, M ≤ m → u.length ≥ 0 →
      (lget u l).coeff m = 0 := fun u hu l m hm _ => by
    rw [← CPolynomial.toPoly_coeff]
    refine coeff_eq_zero_of_natDegree_lt ?_
    have := lget_natDegree_lt hu l
    rw [CPolynomial.natDegree_toPoly] at this
    omega
  have hcol : ∀ j : Fin cols.length, cols.getD j [] ∈ cols ∨ cols.getD j [] = rhs := fun j => by
    left; rw [List.getD_eq_getElem _ _ j.2]; exact List.getElem_mem j.2
  have hrow : ∀ (l : Fin n) (m : Fin M), ((linMat n M cols).map (algebraMap K F) *ᵥ x) (finProdFinEquiv (l, m)) =
      ∑ j, x j * algebraMap K F ((lget (cols.getD j []) l).coeff m) := fun l m => by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, linMat, Equiv.symm_apply_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hvec : ∀ (l : Fin n) (m : Fin M), linVec n M rhs (finProdFinEquiv (l, m)) = (lget rhs l).coeff m :=
    fun l m => by simp only [linVec, Equiv.symm_apply_apply]
  have hpoly : ∀ l m, (∑ j, Polynomial.C (x j) * (tp (lget (cols.getD j []) l)).map (algebraMap K F)).coeff m =
      ∑ j, x j * algebraMap K F ((lget (cols.getD j []) l).coeff m) := fun l m => by
    rw [finsetSum_coeff]
    exact Finset.sum_congr rfl fun j _ => by rw [coeff_C_mul, coeff_tp_map]
  constructor
  · intro h l hl
    ext m
    rw [hpoly, coeff_tp_map]
    by_cases hm : m < M
    · have := congrFun h (finProdFinEquiv (⟨l, hl⟩, ⟨m, hm⟩))
      rw [hrow, hvec] at this
      exact this
    · rw [hdeg rhs (Or.inr rfl) l m (by omega) (Nat.zero_le _), map_zero]
      exact Finset.sum_eq_zero fun j _ => by
        rw [hdeg _ (hcol j) l m (by omega) (Nat.zero_le _), map_zero, mul_zero]
  · intro h
    funext r
    obtain ⟨⟨l, m⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [hrow, hvec, ← hpoly, h l l.2, coeff_tp_map]

end Sys

end Risch.GK.M4.P5
