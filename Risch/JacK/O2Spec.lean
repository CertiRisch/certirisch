import Risch.JacK.O2Lam
import Risch.JacK.SpecInputs

/-!
# ADR 0027 K5 (T8, Lemma S's input at a conjugate pair)

`conj_spec_input`: with `Y = s·Y₀` and `A + BY = W^N h` over `𝒪₂` (`deg W = k`), the coefficients of
`A + BY` below `Nk` lie in `p𝒪₂`, so both coordinates `A(c + t)` and `B(c + t)Y₀` vanish mod `p` to
order `Nk`: `(x − c̄)^{Nk} ∣ Ā, B̄`.
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

open Risch.Jac.Padic (sh)

lemma coeff_mul_mem_of_lt {P : Polynomial Q.R} (hP : P.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    (g : PowerSeries Q.R) {n : ℕ} (hn : n < P.natDegree) :
    PowerSeries.coeff n ((P : PowerSeries Q.R) * g) ∈ IsLocalRing.maximalIdeal Q.R := by
  rw [PowerSeries.coeff_mul]
  refine Ideal.sum_mem _ fun ij hij => ?_
  have : ij.1 < P.natDegree := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij; omega
  rw [Polynomial.coeff_coe]
  exact Ideal.mul_mem_right _ _ (hP.mem this)

lemma red_coeff_eq_zero_of_dvd {x : Q.R} {a b : ℤ_[p]} (hx : (x : 𝕂) = ψ a + ψ b * Q.s)
    (hm : x ∈ IsLocalRing.maximalIdeal Q.R) : red a = 0 ∧ red b = 0 := by
  rw [Q.maximalIdeal_eq, ← pow_one (p : Q.R), Q.mem_span_pow_iff hx 1, pow_one] at hm
  have h : ∀ z : ℤ_[p], (p : ℤ_[p]) ∣ z → red z = 0 := fun z ⟨w, hw⟩ => by
    rw [hw, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
  exact ⟨h _ hm.1, h _ hm.2⟩

lemma X_pow_dvd_of_red {F : PowerSeries ℤ_[p]} {m : ℕ} (h : ∀ n < m, red (PowerSeries.coeff n F) = 0) :
    PowerSeries.X ^ m ∣ PowerSeries.map red F := by
  rw [PowerSeries.X_pow_dvd_iff]; intro n hn; rw [PowerSeries.coeff_map]; exact h n hn

/-- **Lemma S's input at a conjugate pair** (`Y = s·Y₀`, zeros `W^N` over `𝒪₂`, `deg W = k`):
`(x − c̄)^{Nk} ∣ Ā, B̄`. -/
theorem conj_spec_input {A B : ℤ_[p][X]} {c : ℤ_[p]} {Y₀ : PowerSeries ℤ_[p]} {Wq : Polynomial Q.R}
    {hq : PowerSeries Q.R} (hY0 : IsUnit (PowerSeries.constantCoeff Y₀))
    (hW : Wq.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) {N k : ℕ} (hWk : Wq.natDegree = k)
    (hG : PowerSeries.map Q.e₂ (sh c A) + PowerSeries.map Q.e₂ (sh c B * Y₀) * PowerSeries.C ⟨Q.s, 0, 1, by simp⟩ =
      ((Wq ^ N : Polynomial Q.R) : PowerSeries Q.R) * hq) :
    (X - C (red c)) ^ (N * k) ∣ A.map red ∧ (X - C (red c)) ^ (N * k) ∣ B.map red := by
  have hWN' : ∀ M : ℕ, (Wq ^ M).IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R) := by
    intro M
    induction M with
    | zero => rw [pow_zero]; exact ⟨⟨fun h => by simp [natDegree_one] at h⟩, monic_one⟩
    | succ n ih => rw [pow_succ]; exact ih.mul hW
  have hWN := hWN' N
  have hdegN : (Wq ^ N).natDegree = N * k := by rw [hW.monic.natDegree_pow, hWk]
  have hcoef : ∀ n < N * k, red (PowerSeries.coeff n (sh c A)) = 0 ∧
      red (PowerSeries.coeff n (sh c B * Y₀)) = 0 := by
    intro n hn
    have hm := coeff_mul_mem_of_lt hWN hq (by rw [hdegN]; exact hn)
    rw [← hG] at hm
    refine red_coeff_eq_zero_of_dvd ?_ hm
    simp only [map_add, PowerSeries.coeff_mul_C, PowerSeries.coeff_map]
    rfl
  have hA := X_pow_dvd_of_red fun n hn => (hcoef n hn).1
  have hBY := X_pow_dvd_of_red fun n hn => (hcoef n hn).2
  have hYr : IsUnit (PowerSeries.map red Y₀) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hY0.map red
  rw [map_mul] at hBY
  have hB := (hYr.dvd_mul_right).1 hBY
  rw [map_red_sh] at hA hB
  have toP : ∀ {P : (ZMod p)[X]}, PowerSeries.X ^ (N * k) ∣ (P : PowerSeries (ZMod p)) →
      X ^ (N * k) ∣ P := fun {P} h => by
    rw [PowerSeries.X_pow_dvd_iff] at h
    exact Polynomial.X_pow_dvd_iff.2 fun n hn => by simpa [Polynomial.coeff_coe] using h n hn
  exact ⟨Risch.Jac.Padic.dvd_of_shift (toP hA), Risch.Jac.Padic.dvd_of_shift (toP hB)⟩

end Risch.JacK.O2
