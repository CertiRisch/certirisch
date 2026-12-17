import Risch.GC.C6.C5b.Defs
import Risch.GC.C6.C5b.InfBoundK
import Risch.AlgC.M4.Step234e

/-!
# ADR 0065 C5b-2: step 4 of Theorem CK′ (§10.4; common to §10's route and amendment B)

From (3C), `t^{Nd} ∣ b̄ᵢ(x̄_A + t)` for every coordinate of `ψ̄`, and (1C), `deg bᵢ + δᵢ ≤ Nd` with `δᵢ ≥ 1` for
`i ≥ 1` (C1's `checkAccept`), every `b̄ᵢ` with `i ≥ 1` vanishes and `b̄₀ = c̄·(x − x̄_A)^{Nd}` with `c̄ ≠ 0` (step 1's
`p`-unit coefficient): the conclusion of C5b-I2 (4C). M4's `eq_zero_of_dvd_comp` and `eq_C_mul_of_dvd_comp`, with `δᵢ`
for M4's power-basis index `k`.
-/

open Polynomial Risch.GC

namespace Risch.GC.C5b.OverK

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

variable {C : Curve K}

/-- C1's `δ`: `δ₀ = 0` and `δᵢ ≥ 1` for `i ≥ 1`, and `n ≥ 2`. -/
theorem delta_facts {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true) :
    2 ≤ C.n ∧ δ.getD 0 0 = 0 ∧ ∀ i : ℕ, i < C.n → i ≠ 0 → 1 ≤ δ.getD i 0 := by
  have h := hA
  unfold Risch.GC.AC.checkAccept at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmax, -⟩, -⟩, hlen⟩, hδ0⟩, hδi⟩, -⟩, -⟩, -⟩ := h
  have hval : C.Valid = true := by
    have := hmax; simp only [checkMax, checkMaxAt, Bool.and_eq_true] at this
    exact this.1.1.1.1.1.1.1.1.1.1
  simp only [Curve.Valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hval
  refine ⟨hval.1, ?_, fun i hi hi0 => ?_⟩
  · have hpos : 0 < δ.length := by omega
    rw [List.getD_eq_getElem _ _ hpos]
    rw [List.getD_eq_getElem _ _ hpos] at hδ0
    exact hδ0
  · rcases hδi i hi with h0 | h1
    · exact absurd h0 hi0
    · exact h1

/-- **Step 4 (C5b-I2's conclusion from (3C) and (1C)).** -/
theorem step4_main {B Bi : OrderBasis K} {mc mci : MaxCert K} {δ : List ℤ}
    (hA : Risch.GC.AC.checkAccept C B mc Bi mci δ = true)
    (R : Risch.GC.K.DegOnePrime K) [Fact R.p.Prime] (σ : K →+* ℚ_[R.p]) (hR : R.Realizes σ)
    (xA : K) (M : ℕ) (b : Fin C.n → Polynomial K)
    (hdeg : ∀ i : Fin C.n, b i ≠ 0 → ((b i).natDegree : ℤ) + δ.getD i 0 ≤ (M : ℕ))
    (hb1 : ∃ i k, R.res ((b i).coeff k) ≠ 0)
    (hdiv : ∀ i : Fin C.n,
      (X : (ZMod R.p)[X]) ^ M ∣ (Risch.AlgC.M4.resPoly R (b i)).comp (X + Polynomial.C (R.res xA))) :
    ∃ cbar : ZMod R.p, cbar ≠ 0 ∧ ∀ i : Fin C.n,
      Risch.AlgC.M4.resPoly R (b i) =
        if (i : ℕ) = 0 then Polynomial.C cbar * (X - Polynomial.C (R.res xA)) ^ M else 0 := by
  classical
  obtain ⟨hn, hδ0, hδi⟩ := delta_facts hA
  have hres0 : R.res 0 = 0 := by
    rw [← hR.res_eq 0 (by simp)]
    have : (⟨σ 0, by simp⟩ : ℤ_[R.p]) = 0 := Subtype.ext (by simp)
    rw [this]; exact map_zero _
  have hk1 : ∀ i : Fin C.n, (i : ℕ) ≠ 0 → Risch.AlgC.M4.resPoly R (b i) = 0 := by
    intro i hi
    by_cases hbi : b i = 0
    · rw [hbi, Risch.AlgC.M4.resPoly_zero]
    · refine Risch.AlgC.M4.eq_zero_of_dvd_comp _ (R.res xA) M ?_ (hdiv i)
      have h1 := Risch.AlgC.M4.natDegree_resPoly_le R hres0 (b i)
      have h2 := hdeg i hbi
      have h3 := hδi i i.2 hi
      omega
  set i0 : Fin C.n := ⟨0, by omega⟩
  obtain ⟨cbar, hc⟩ := Risch.AlgC.M4.eq_C_mul_of_dvd_comp (Risch.AlgC.M4.resPoly R (b i0)) (R.res xA) M (by
    by_cases hbk : b i0 = 0
    · rw [hbk, Risch.AlgC.M4.resPoly_zero, natDegree_zero]; exact Nat.zero_le _
    · have h1 := Risch.AlgC.M4.natDegree_resPoly_le R hres0 (b i0)
      have h2 := hdeg i0 hbk
      have h3 : δ.getD (i0 : ℕ) 0 = 0 := hδ0
      omega) (hdiv i0)
  refine ⟨cbar, fun h0 => ?_, fun i => ?_⟩
  · obtain ⟨i, k, hik⟩ := hb1
    apply hik
    rw [← Risch.AlgC.M4.coeff_resPoly R hres0]
    by_cases hi : (i : ℕ) = 0
    · have : i = i0 := Fin.ext hi
      rw [this, hc, h0, map_zero, zero_mul, Polynomial.coeff_zero]
    · rw [hk1 i hi, Polynomial.coeff_zero]
  · split_ifs with hi
    · have : i = i0 := Fin.ext hi
      rw [this, hc]
    · exact hk1 i hi

end Risch.GC.C5b.OverK
