import Risch.G5.S0Small

/-!
# ADR 0038 S1, part 4: the degree bound for the residue step

`qk_deg`: if `z = Q(x, y)` has `v_∞(z) ≤ v_∞(x)ᴷ`, then for `Q_k = (Q − (x − x_A)ᴷ)ᵏ` and a row
`(i, j)` of the holomorphic basis (`n·i + n + 1 ≤ j·deg f`), `xⁱ` times `Q_k`'s `yʲ`-coordinate is
`0` or of degree `< kK − 1` (`inf_wdeg` with `M = kK`).
-/

namespace Risch.G5

open Risch.GC Polynomial CompPoly

variable (C : Curve) [Fact (Irreducible C.toPolyK)]

lemma toFF_C (a : ℚ[X]) : toFF C (AdjoinRoot.mk C.toPoly (Polynomial.C a)) = algebraMap ℚ[X] (FF C) a := by
  rw [toFF, AdjoinRoot.lift_mk, eval₂_C]

theorem qk_deg (f : PQ) (hf : superF C = some f) (hgcd : Nat.gcd C.n f.natDegree = 1)
    (w : InfPlace C) (Q : ℚ[X][X]) (xA : ℚ) (K : ℕ)
    (hzv : Place.val C (.inr w) (toFF C (AdjoinRoot.mk C.toPoly Q)) ≤ Place.val C (.inr w) (xF C) ^ K)
    (k : ℕ) (i j : ℕ) (hj : j < C.n) (hij : C.n * i + C.n + 1 ≤ j * f.natDegree) :
    Polynomial.natDegree ((X : ℚ[X]) ^ i *
        coords C ((Q - Polynomial.C ((X - Polynomial.C xA) ^ K)) ^ k) ⟨j, hj⟩) < k * K - 1 ∨
      (X : ℚ[X]) ^ i * coords C ((Q - Polynomial.C ((X - Polynomial.C xA) ^ K)) ^ k) ⟨j, hj⟩ = 0 := by
  set Qk := (Q - Polynomial.C ((X - Polynomial.C xA) ^ K)) ^ k
  set c := coords C Qk ⟨j, hj⟩
  by_cases hc : c = 0
  · right; rw [hc, mul_zero]
  left
  -- `v_∞(Q_k) ≤ v_∞(x)^{kK}`
  have ht : toFF C (AdjoinRoot.mk C.toPoly (Polynomial.C ((X - Polynomial.C xA) ^ K))) =
      algebraMap ℚ[X] (FF C) ((X - Polynomial.C xA) ^ K) := toFF_C C _
  have htv : vInf C w (algebraMap ℚ[X] (FF C) ((X - Polynomial.C xA) ^ K)) = vInf C w (xF C) ^ K := by
    rw [map_pow, map_pow, vInf_poly C w _ (X_sub_C_ne_zero xA), natDegree_X_sub_C, pow_one]
  have hval : Place.val C (.inr w) (toFF C (AdjoinRoot.mk C.toPoly Qk)) ≤
      Place.val C (.inr w) (xF C) ^ (k * K) := by
    have hQk : toFF C (AdjoinRoot.mk C.toPoly Qk) =
        (toFF C (AdjoinRoot.mk C.toPoly Q) - algebraMap ℚ[X] (FF C) ((X - Polynomial.C xA) ^ K)) ^ k := by
      rw [← ht]; simp only [Qk, map_pow, map_sub]
    rw [hQk, ← vInf_apply, ← vInf_apply, map_pow, mul_comm, pow_mul]
    rw [← vInf_apply, ← vInf_apply] at hzv
    refine pow_le_pow_left₀ zero_le ?_ k
    refine le_trans (Valuation.map_sub _ _ _) (max_le hzv ?_)
    rw [htv]
  have hdeg := inf_wdeg C f hf hgcd w (coords C Qk) _ (inR_coords C f hf Qk) (k * K) hval ⟨j, hj⟩ hc
  rw [natDegree_X_pow_mul _ hc]
  have hn : 0 < C.n := by omega
  -- `n·(deg c + i + 1) < n·kK`
  have h1 : C.n * (c.natDegree + i + 1) < C.n * (k * K) := by
    have : C.n * (c.natDegree + i + 1) = C.n * c.natDegree + (C.n * i + C.n) := by ring
    rw [this]
    have hd' : C.n * c.natDegree + j * f.natDegree ≤ C.n * (k * K) := hdeg
    omega
  have h2 := Nat.lt_of_mul_lt_mul_left h1
  omega

end Risch.G5
