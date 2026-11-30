import Risch.G5.K.S0Small
import Risch.G5.K.InfBound
import Risch.G5.Base.S0Small

/-!
# K0-3 step 5: ADR 0038 S1, part 4 over `K`: the degree bound for the residue step

`main`'s `toFF_C`, `qk_deg` over `K` (no map; `inf_wdegK`, `vInf_polyK`).
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial CompPoly

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable (C : Curve K) [Fact (Irreducible C.toPolyK)]

lemma toFF_CK (a : K[X]) :
    toFFK C (AdjoinRoot.mk C.toPoly (Polynomial.C a)) = algebraMap K[X] (FF C) a := by
  rw [toFFK, AdjoinRoot.lift_mk, eval₂_C]

theorem qk_degK (f : Poly K) (hf : Risch.GC.K.superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (w : Risch.GC.K.InfPlace C) (Q : K[X][X]) (xA : K) (Kc : ℕ)
    (hzv : Risch.GC.K.Place.val C (.inr w) (toFFK C (AdjoinRoot.mk C.toPoly Q)) ≤
      Risch.GC.K.Place.val C (.inr w) (xF C) ^ Kc)
    (k : ℕ) (i j : ℕ) (hj : j < C.n) (hij : C.n * i + C.n + 1 ≤ j * f.natDegree) :
    Polynomial.natDegree ((X : K[X]) ^ i *
        coordsK C ((Q - Polynomial.C ((X - Polynomial.C xA) ^ Kc)) ^ k) ⟨j, hj⟩) < k * Kc - 1 ∨
      (X : K[X]) ^ i * coordsK C ((Q - Polynomial.C ((X - Polynomial.C xA) ^ Kc)) ^ k) ⟨j, hj⟩ = 0 := by
  set Qk := (Q - Polynomial.C ((X - Polynomial.C xA) ^ Kc)) ^ k
  set c := coordsK C Qk ⟨j, hj⟩
  by_cases hc : c = 0
  · right; rw [hc, mul_zero]
  left
  have ht : toFFK C (AdjoinRoot.mk C.toPoly (Polynomial.C ((X - Polynomial.C xA) ^ Kc))) =
      algebraMap K[X] (FF C) ((X - Polynomial.C xA) ^ Kc) := toFF_CK C _
  have htv : vInf C w (algebraMap K[X] (FF C) ((X - Polynomial.C xA) ^ Kc)) = vInf C w (xF C) ^ Kc := by
    rw [map_pow, map_pow, vInf_polyK C w _ (X_sub_C_ne_zero xA), natDegree_X_sub_C, pow_one]
  have hval : Risch.GC.K.Place.val C (.inr w) (toFFK C (AdjoinRoot.mk C.toPoly Qk)) ≤
      Risch.GC.K.Place.val C (.inr w) (xF C) ^ (k * Kc) := by
    have hQk : toFFK C (AdjoinRoot.mk C.toPoly Qk) =
        (toFFK C (AdjoinRoot.mk C.toPoly Q) - algebraMap K[X] (FF C) ((X - Polynomial.C xA) ^ Kc)) ^ k := by
      rw [← ht]; simp only [Qk, map_pow, map_sub]
    rw [hQk, ← vInf_applyK, ← vInf_applyK, map_pow, mul_comm, pow_mul]
    rw [← vInf_applyK, ← vInf_applyK] at hzv
    refine pow_le_pow_left₀ zero_le ?_ k
    refine le_trans (Valuation.map_sub _ _ _) (max_le hzv ?_)
    rw [htv]
  have hdeg := inf_wdegK C f hf hgcd w (coordsK C Qk) _ (inR_coordsK C f hf Qk) (k * Kc) hval ⟨j, hj⟩ hc
  rw [natDegree_X_pow_mul _ hc]
  have hn : 0 < C.n := by omega
  have h1 : C.n * (c.natDegree + i + 1) < C.n * (k * Kc) := by
    have : C.n * (c.natDegree + i + 1) = C.n * c.natDegree + (C.n * i + C.n) := by ring
    rw [this]
    have hd' : C.n * c.natDegree + j * f.natDegree ≤ C.n * (k * Kc) := hdeg
    omega
  have h2 := Nat.lt_of_mul_lt_mul_left h1
  omega

end Risch.G5.K
