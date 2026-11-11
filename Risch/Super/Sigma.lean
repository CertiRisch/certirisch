import Risch.Super.Field
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# ADR 0019 S2: the automorphisms `y ↦ ω·y` and the eigen-projections

`ζ ∈ C` is a primitive `n`-th root of unity (`C` is algebraically closed of characteristic 0). For
`ωⁿ = 1`, `σ_ω` (`SupRealization.sig`) is the `C(x)`-automorphism `y ↦ ω·y` of `L` (`liftN`); it
commutes with the derivation (`sig_deriv`). The projection onto the `y^k`-component is the average
`(1/n)·Σ_j ζ^{−jk}·σ_{ζ^j}` (`proj_eq_sum`).
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Super

open Risch Risch.Run Risch.G0 Risch.Hyp Polynomial
open scoped Differential

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L] {inp : SupInput}

/-! ## A primitive `n`-th root of unity -/

lemma exists_zeta {n : ℕ} (hn : 0 < n) : ∃ ζ : C, IsPrimitiveRoot ζ n := by
  have : NeZero ((n : ℕ) : C) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  exact HasEnoughRootsOfUnity.exists_isPrimitiveRoot C n

/-- A primitive `n`-th root of unity in `C`. -/
noncomputable def zeta (C : Type u) [Field C] [IsAlgClosed C] [CharZero C] (n : ℕ) : C :=
  if h : 0 < n then (exists_zeta h).choose else 1

lemma zeta_prim {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (zeta C n) n := by
  rw [zeta, dif_pos hn]; exact (exists_zeta hn).choose_spec

/-- `Σ_{j<n} (ζ^e)^j` is `n` if `n ∣ e`, else `0`. -/
lemma sum_zeta_pow {n : ℕ} (hn : 0 < n) (e : ℕ) :
    ∑ j ∈ Finset.range n, (zeta C n ^ e) ^ j = if n ∣ e then (n : C) else 0 := by
  have hz := zeta_prim (C := C) hn
  split_ifs with h
  · obtain ⟨m, rfl⟩ := h
    rw [pow_mul, hz.pow_eq_one, one_pow]; simp
  · have hne : zeta C n ^ e ≠ 1 := fun h1 => h ((hz.pow_eq_one_iff_dvd e).mp h1)
    have hpow : (zeta C n ^ e) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    have := geom_sum_mul (zeta C n ^ e) n
    rw [hpow, sub_self] at this
    exact (mul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne)

/-! ## `σ_ω` -/

section Sig

variable {c : SupCert} (hc : checkCurve inp c = true) (R : SupRealization inp C L)
include hc

/-- `σ_ω : y ↦ ω·y`, for `ωⁿ = 1`. -/
noncomputable def SupRealization.sig (ω : C) (hω : ω ^ inp.n = 1) : L →+* L :=
  R.liftN hc R.psi (algebraMap C L ω * R.y) (by
    rw [mul_pow, ← map_pow, hω, map_one, one_mul, R.y_pow])

lemma SupRealization.sig_psi (ω : C) (hω : ω ^ inp.n = 1) (a : RatFunc C) :
    R.sig hc ω hω (R.psi a) = R.psi a := R.liftN_psi hc _ _ _ a

lemma SupRealization.sig_y (ω : C) (hω : ω ^ inp.n = 1) :
    R.sig hc ω hω R.y = algebraMap C L ω * R.y := R.liftN_y hc _ _ _

lemma SupRealization.sig_algebraMap (ω : C) (hω : ω ^ inp.n = 1) (a : C) :
    R.sig hc ω hω (algebraMap C L a) = algebraMap C L a := by
  rw [← R.psi_C, R.sig_psi]

lemma SupRealization.sig_mono (ω : C) (hω : ω ^ inp.n = 1) (a : RatFunc C) (k : ℕ) :
    R.sig hc ω hω (R.psi a * R.y ^ k) = algebraMap C L (ω ^ k) * (R.psi a * R.y ^ k) := by
  rw [map_mul, map_pow, R.sig_psi, R.sig_y, mul_pow, map_pow]; ring

/-- `σ_ω` commutes with the derivation. -/
lemma SupRealization.sig_deriv (ω : C) (hω : ω ^ inp.n = 1) (z : L) :
    R.sig hc ω hω z′ = (R.sig hc ω hω z)′ := by
  rw [R.decomp hc z]
  simp only [map_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [R.deriv_mono hc, R.sig_mono, R.sig_mono, Derivation.leibniz, R.const, smul_zero, add_zero,
    smul_eq_mul, R.deriv_mono hc]

/-- The eigen-projection: `n·psi(co z k)·y^k = Σ_{j<n} ζ^{(n−k)j}·σ_{ζ^j}(z)` for `k < n`. -/
lemma SupRealization.proj_eq_sum (z : L) {k : ℕ} (hk : k < inp.n) :
    (inp.n : L) * (R.psi (R.co hc z k) * R.y ^ k) =
      ∑ j ∈ Finset.range inp.n, algebraMap C L (zeta C inp.n ^ ((inp.n - k) * j)) *
        R.sig hc (zeta C inp.n ^ j)
          (by rw [← pow_mul, mul_comm, pow_mul, (zeta_prim (by omega)).pow_eq_one, one_pow]) z := by
  have hn : 0 < inp.n := by omega
  conv_rhs => rw [R.decomp hc z]
  simp only [map_sum, R.sig_mono, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ m ∈ Finset.range inp.n, ∑ j ∈ Finset.range inp.n,
      algebraMap C L (zeta C inp.n ^ ((inp.n - k) * j)) *
        (algebraMap C L ((zeta C inp.n ^ j) ^ m) * (R.psi (R.co hc z m) * R.y ^ m)) =
      (if m = k then (inp.n : L) else 0) * (R.psi (R.co hc z m) * R.y ^ m) := by
    intro m hm
    rw [Finset.mem_range] at hm
    simp_rw [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
    congr 1
    have e : ∀ j, zeta C inp.n ^ ((inp.n - k) * j) * (zeta C inp.n ^ j) ^ m =
        (zeta C inp.n ^ (inp.n - k + m)) ^ j := fun j => by
      simp only [← pow_mul]; rw [← pow_add]; congr 1; ring
    simp_rw [e]
    rw [sum_zeta_pow hn]
    have hdvd : inp.n ∣ inp.n - k + m ↔ m = k := by
      constructor
      · rintro ⟨q, hq⟩
        have h1 : q < 2 := by
          by_contra h; replace h := not_lt.mp h
          have : inp.n * 2 ≤ inp.n * q := Nat.mul_le_mul_left _ h
          omega
        interval_cases q <;> omega
      · rintro rfl; exact ⟨1, by omega⟩
    by_cases hmk : m = k
    · subst hmk; rw [if_pos (hdvd.mpr rfl), if_pos rfl, map_natCast]
    · simp [hmk, show ¬ inp.n ∣ inp.n - k + m from fun h => hmk (hdvd.mp h)]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range inp.n) k, if_pos (Finset.mem_range.mpr hk)]

end Sig

end Risch.Super
