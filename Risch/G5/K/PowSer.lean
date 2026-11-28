import Risch.G5.K.ResStep
import Risch.G5.K.TaylorPrefix
import Risch.G5.Base.PowSer

/-!
# K0-3 step 5: ADR 0038 P7, part 1 over `K`: `powSerK` computes `F^α`

`powSer_specσ`: `main`'s `powSer_spec` over `K`, the list's entries read in the series' field `L`
through `σ : K →+* L` (`main`: `ℚ → L` by the cast; class σ (kind 1), for every `σ`).
`coeff_rec` (over any field) is reused.
-/

set_option linter.unusedSectionVars false

namespace Risch.G5.K

open Risch.GC Risch.GC.K Polynomial

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The new coefficient of `psStep` (G5b's step of `powSerK`). -/
def pwRecK (α : K) (F s : List K) (k : ℕ) : K :=
  ((List.range (k + 1)).map fun (i : ℕ) =>
    (α * ((i : K) + 1) - ((k : K) - i)) * sgetK F (i + 1) * sgetK s (k - i)).sum / ((k : K) + 1)

lemma psStep_eqK (α : K) (F s : List K) (k : ℕ) : psStep α F s k = s ++ [pwRecK α F s k] := rfl

lemma sget_psIter_zeroK (α : K) (F : List K) (m : ℕ) : sgetK (psIter α F m) 0 = 1 := by
  rw [sget_psIter_monoK α F 0 m (Nat.zero_le _) 0 le_rfl]; rfl

lemma sget_psIter_newK (α : K) (F : List K) (k : ℕ) :
    sgetK (psIter α F (k + 1)) (k + 1) = pwRecK α F (psIter α F k) k := by
  rw [psIter_succK, psStep_eqK, sgetK, List.getD_append_right _ _ _ _ (by rw [length_psIterK])]
  simp [length_psIterK]

/-- **`powSerK` computes `F^α`**, read through `σ`. -/
theorem powSer_specσ {L : Type*} [Field L] [CharZero L] (σ : K →+* L) (α : K) (F : List K)
    (Fs G : PowerSeries L) (m : ℕ)
    (hF : ∀ i ≤ m, σ (sgetK F i) = PowerSeries.coeff i Fs)
    (hF0 : PowerSeries.coeff 0 Fs = 1) (hG0 : PowerSeries.coeff 0 G = 1)
    (hode : Fs * PowerSeries.derivative G = PowerSeries.C (σ α) * PowerSeries.derivative Fs * G) :
    ∀ k ≤ m, σ (sgetK (powSerK α F (m + 1)) k) = PowerSeries.coeff k G := by
  rw [powSer_eq_psIterK, Nat.add_sub_cancel]
  have key : ∀ k, k ≤ m → ∀ i ≤ k, σ (sgetK (psIter α F k) i) = PowerSeries.coeff i G := by
    intro k
    induction k with
    | zero =>
      intro _ i hi
      rw [Nat.le_zero.1 hi, sget_psIter_zeroK, map_one, hG0]
    | succ k ih =>
      intro hk i hi
      rcases Nat.lt_or_ge i (k + 1) with hlt | hge
      · rw [sget_psIter_monoK α F k (k + 1) (by omega) i (by omega)]; exact ih (by omega) i (by omega)
      · have hi' : i = k + 1 := by omega
        subst hi'
        rw [sget_psIter_newK]
        have hk1 : ((k : L) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hk1K : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hrec := G5.coeff_rec (σ α) Fs G hF0 hode k
        have hsum : σ (pwRecK α F (psIter α F k) k) * ((k : L) + 1) =
            ∑ i ∈ Finset.range (k + 1), (σ α * ((i : L) + 1) - ((k : L) - i)) *
              PowerSeries.coeff (i + 1) Fs * PowerSeries.coeff (k - i) G := by
          unfold pwRecK
          rw [map_div₀, map_list_sum, map_add, map_natCast, map_one, div_mul_cancel₀ _ hk1,
            List.map_map]
          show (List.map _ (List.range (k + 1))).sum = _
          rw [show ∀ (h : ℕ → L) (n : ℕ), ((List.range n).map h).sum = ∑ i ∈ Finset.range n, h i from
            fun h n => rfl]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.1 hi
          simp only [Function.comp, map_mul, map_sub, map_add, map_natCast, map_one]
          rw [hF (i + 1) (by omega), ih (by omega) (k - i) (Nat.sub_le _ _)]
        apply mul_right_cancel₀ hk1
        rw [hsum, mul_comm (PowerSeries.coeff (k + 1) G), hrec]
  have := key m le_rfl
  intro k hk
  exact this k hk

end Risch.G5.K
