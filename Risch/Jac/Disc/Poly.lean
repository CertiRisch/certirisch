import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.RingDivision
import Risch.Lint.DroppedHyp

/-!
# Tiny Abel, part 1: the residue of a polynomial fraction `Q / W` (`W` monic)

`resP W Q := coeff_{deg W - 1} (Q mod W)`. Over a field this is the sum of the residues of
`Q dt / W` at the roots of `W` (equivalently minus the residue at `∞`). Proved here, over any
commutative domain:
* linearity (`resL`),
* `resP (W * V) (Q * V) = resP W Q` for `V` monic (representation independence),
* `resP W (Q * W) = 0`,
* exactness: `resP (W ^ (m + 1)) (G' W - m G W') = 0` (the residue of `d (G / W ^ m)` is 0).

ADR 0023 (signed off 2026-11-12), stage J1–J4 (the kernel theorem). Ported from the spike
(`spike/jacobian` `1791087`, `lean/TinyAbel/Poly.lean`): namespace `Risch.Jac.Padic`, imports
minimized, deprecated names replaced; proofs otherwise unchanged.
-/

open Polynomial

namespace Risch.Jac.Padic

variable {R : Type*} [CommRing R]

/-- The residue functional `Q ↦ coeff_{deg W - 1} (Q mod W)`, as a linear map. -/
noncomputable def resL (W : R[X]) : R[X] →ₗ[R] R :=
  (lcoeff R (W.natDegree - 1)).comp (modByMonicHom W)

/-- `resP W Q` is the total residue of `Q dt / W`. -/
noncomputable def resP (W Q : R[X]) : R := resL W Q

lemma resP_def (W Q : R[X]) : resP W Q = (Q %ₘ W).coeff (W.natDegree - 1) := rfl

lemma resP_add (W Q₁ Q₂ : R[X]) : resP W (Q₁ + Q₂) = resP W Q₁ + resP W Q₂ :=
  map_add (resL W) _ _

lemma resP_sub (W Q₁ Q₂ : R[X]) : resP W (Q₁ - Q₂) = resP W Q₁ - resP W Q₂ :=
  map_sub (resL W) _ _

lemma resP_C_mul (W Q : R[X]) (c : R) : resP W (C c * Q) = c * resP W Q := by
  rw [← smul_eq_C_mul]; exact map_smul (resL W) c Q

lemma resP_sum {ι : Type*} (s : Finset ι) (W : R[X]) (Q : ι → R[X]) :
    resP W (∑ i ∈ s, Q i) = ∑ i ∈ s, resP W (Q i) :=
  map_sum (resL W) _ _

lemma resP_one_left (Q : R[X]) : resP 1 Q = 0 := by
  simp [resP_def, modByMonic_one]

lemma resP_of_natDegree_eq_zero {W : R[X]} (hW : W.Monic) (h0 : W.natDegree = 0) (Q : R[X]) :
    resP W Q = 0 := by
  rw [eq_one_of_monic_natDegree_zero hW h0, resP_one_left]

/-- `resP W (Q * W) = 0`: a polynomial has no residue. -/
lemma resP_mul_self {W : R[X]} (hW : W.Monic) (Q : R[X]) : resP W (Q * W) = 0 := by
  rw [resP_def, (modByMonic_eq_zero_iff_dvd hW).2 (dvd_mul_left W Q), coeff_zero]

variable [IsDomain R]

/-- `(Q V) mod (W V) = (Q mod W) V` for monic `W`, `V`. -/
lemma mul_modByMonic_mul {W V : R[X]} (hW : W.Monic) (hV : V.Monic) (Q : R[X]) :
    (Q * V) %ₘ (W * V) = (Q %ₘ W) * V := by
  have hWV : (W * V).Monic := hW.mul hV
  refine (div_modByMonic_unique (Q /ₘ W) _ hWV ⟨?_, ?_⟩).2
  · have := modByMonic_add_div Q W
    calc Q %ₘ W * V + W * V * (Q /ₘ W) = (Q %ₘ W + W * (Q /ₘ W)) * V := by ring
      _ = Q * V := by rw [this]
  · rw [degree_mul, degree_mul]
    exact WithBot.add_lt_add_right (degree_eq_bot.not.2 hV.ne_zero) (degree_modByMonic_lt Q hW)

/-- Representation independence: `resP (W V) (Q V) = resP W Q` for monic `W`, `V`. -/
lemma resP_mul_mul {W V : R[X]} (hW : W.Monic) (hV : V.Monic) (Q : R[X]) :
    resP (W * V) (Q * V) = resP W Q := by
  rcases Nat.eq_zero_or_pos W.natDegree with h0 | hpos
  · rw [resP_of_natDegree_eq_zero hW h0, eq_one_of_monic_natDegree_zero hW h0, one_mul,
      resP_def, (modByMonic_eq_zero_iff_dvd hV).2 (dvd_mul_left V Q), coeff_zero]
  rw [resP_def, resP_def, mul_modByMonic_mul hW hV, hW.natDegree_mul hV]
  have hle : (Q %ₘ W).natDegree ≤ W.natDegree - 1 := by
    have := natDegree_modByMonic_lt Q hW (by
      intro h1; rw [h1, natDegree_one] at hpos; exact lt_irrefl 0 hpos)
    omega
  have : W.natDegree + V.natDegree - 1 = (W.natDegree - 1) + V.natDegree := by omega
  rw [this, coeff_mul_add_eq_of_natDegree_le hle le_rfl, hV.coeff_natDegree, mul_one]

/-- A fraction whose numerator has degree below `deg W - 1` has residue 0. -/
lemma resP_eq_zero_of_natDegree_lt {W : R[X]} (hW : W.Monic) {Q : R[X]}
    (h : Q.natDegree < W.natDegree - 1) : resP W Q = 0 := by
  have hdeg : Q.degree < W.degree := by
    rcases eq_or_ne Q 0 with rfl | hQ
    · exact bot_lt_iff_ne_bot.2 (degree_eq_bot.not.2 hW.ne_zero)
    exact degree_lt_degree (by omega)
  rw [resP_def, (modByMonic_eq_self_iff hW).2 hdeg]
  exact coeff_eq_zero_of_natDegree_lt h

/-- Exactness: the residue of `d (G / W ^ m) = (G' W - m G W') / W ^ (m + 1)` is 0. -/
theorem resP_exact {W : R[X]} (hW : W.Monic) (m : ℕ) (G : R[X]) :
    resP (W ^ (m + 1)) (derivative G * W - C (m : R) * G * derivative W) = 0 := by
  induction m generalizing G with
  | zero => simpa using resP_mul_self hW (derivative G)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos W.natDegree with h0 | hpos
    · exact resP_of_natDegree_eq_zero (hW.pow _) (by rw [hW.natDegree_pow, h0, mul_zero]) _
    have hW1 : W ≠ 1 := by rintro rfl; simp at hpos
    have hr : (G %ₘ W).natDegree ≤ W.natDegree - 1 := by
      have := natDegree_modByMonic_lt G hW hW1; omega
    have hG : G = G %ₘ W + W * (G /ₘ W) := (modByMonic_add_div G W).symm
    set r := G %ₘ W
    set q := G /ₘ W
    -- split the numerator
    have hsplit : derivative G * W - C ((m + 1 : ℕ) : R) * G * derivative W =
        (derivative q * W - C (m : R) * q * derivative W) * W +
          (derivative r * W - C ((m + 1 : ℕ) : R) * r * derivative W) := by
      rw [hG]; simp only [derivative_add, derivative_mul, Nat.cast_add, Nat.cast_one, C_add,
        C_1]; ring
    rw [hsplit, resP_add, pow_succ, resP_mul_mul (hW.pow _) hW, ih, zero_add]
    -- the remaining part has small degree
    apply resP_eq_zero_of_natDegree_lt ((hW.pow _).mul hW)
    rw [← pow_succ, hW.natDegree_pow]
    have h1 : (derivative r * W).natDegree ≤ (W.natDegree - 1 - 1) + W.natDegree :=
      (natDegree_mul_le).trans (Nat.add_le_add_right
        ((natDegree_derivative_le r).trans (Nat.sub_le_sub_right hr 1)) _)
    have h2 : (C ((m + 1 : ℕ) : R) * r * derivative W).natDegree ≤
        (W.natDegree - 1) + (W.natDegree - 1) :=
      (natDegree_mul_le).trans (Nat.add_le_add ((natDegree_C_mul_le _ _).trans hr)
        (natDegree_derivative_le W))
    have := natDegree_sub_le (derivative r * W) (C ((m + 1 : ℕ) : R) * r * derivative W)
    have hm : (m + 1 + 1) * W.natDegree = 2 * W.natDegree + m * W.natDegree := by ring
    rw [hm]
    refine lt_of_le_of_lt this (max_lt ?_ ?_)
    · rcases Nat.eq_zero_or_pos r.natDegree with hr0 | hr0
      · rw [derivative_of_natDegree_zero hr0, zero_mul, natDegree_zero]; omega
      · refine lt_of_le_of_lt h1 ?_; omega
    · refine lt_of_le_of_lt h2 ?_; omega

end Risch.Jac.Padic
