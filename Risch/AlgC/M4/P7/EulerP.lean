import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.RingDivision
import Risch.Lint.DroppedHyp

/-!
# ADR 0062 P7 (A1, P7-S2's first step): Euler's identity and weights, in any characteristic

* **Euler** (`coeff_eq_sum_eval_div`): for distinct `v_1, …, v_n` in a field and `G` of degree `< n`,
  `[Yⁿ⁻¹] G = Σ_i G(v_i)/N′(v_i)`, `N = ∏ (Y − v_i)`. This is Lagrange interpolation's leading coefficient, so it
  holds in every characteristic. On the curve, with `N = F(x̄_A + t, Y)` over `𝓀((t))`, it is §2.6's Lemma 3.
* **Weights** (`WtLe P m`: every nonzero `[yᵏ]P` has `deg + k ≤ m`): they add under products (`wtLe_mul`), and
  reduction mod a monic `F` of weight `n = deg_y F` keeps them (`wtLe_modByMonic`). So `[yⁿ⁻¹]((h·w) mod F)` has degree
  `≤ (n − 3) + d − (n − 1) = d − 2` when `h` has weight `n − 3` and `w` weight `d`.
-/

open Polynomial

namespace Risch.AlgC.M4.P7

section Euler

variable {L : Type*} [Field L]

/-- **Euler's identity** (Lagrange's leading coefficient). -/
theorem coeff_eq_sum_eval_div {n : ℕ} (hn : 0 < n) (v : Fin n → L) (hv : Function.Injective v) (G : L[X])
    (hG : G.natDegree < n) :
    G.coeff (n - 1) =
      ∑ i, G.eval (v i) * ((derivative (Lagrange.nodal Finset.univ v)).eval (v i))⁻¹ := by
  classical
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  have hdeg : G.degree < (Finset.univ : Finset (Fin n)).card := by
    rw [hcard]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hG)
  conv_lhs => rw [Lagrange.eq_interpolate (s := Finset.univ) hv.injOn hdeg]
  rw [Lagrange.interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_C_mul, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ i), Lagrange.eval_nodal]
  congr 1
  have hb := Lagrange.natDegree_basis (s := Finset.univ) hv.injOn (Finset.mem_univ i)
  rw [hcard] at hb
  rw [← hb, coeff_natDegree, Lagrange.leadingCoeff_basis hv.injOn (Finset.mem_univ i)]

end Euler

section Weight

variable {K : Type*} [Field K]

/-- Every nonzero `[yᵏ]P` has `deg + k ≤ m`. -/
def WtLe (P : K[X][X]) (m : ℕ) : Prop := ∀ k, P.coeff k ≠ 0 → (P.coeff k).natDegree + k ≤ m

theorem wtLe_mul {P Q : K[X][X]} {a b : ℕ} (hP : WtLe P a) (hQ : WtLe Q b) : WtLe (P * Q) (a + b) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨ij, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hkab : k ≤ a + b := by
    rw [Finset.mem_antidiagonal] at hij
    have h1 := hP ij.1 (left_ne_zero_of_mul hne)
    have h2 := hQ ij.2 (right_ne_zero_of_mul hne)
    omega
  have : (∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * Q.coeff x.2).natDegree ≤ a + b - k := by
    refine natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases h0 : P.coeff x.1 * Q.coeff x.2 = 0
    · rw [h0, natDegree_zero]; exact Nat.zero_le _
    · refine (natDegree_mul_le).trans ?_
      have h1 := hP x.1 (left_ne_zero_of_mul h0)
      have h2 := hQ x.2 (right_ne_zero_of_mul h0)
      omega
  omega

theorem wtLe_sub {P Q : K[X][X]} {m : ℕ} (hP : WtLe P m) (hQ : WtLe Q m) : WtLe (P - Q) m := by
  intro k hk
  rw [coeff_sub] at hk ⊢
  by_cases hp : P.coeff k = 0
  · by_cases hq : Q.coeff k = 0
    · rw [hp, hq, sub_zero] at hk; exact absurd rfl hk
    · rw [hp, zero_sub, natDegree_neg]; exact hQ k hq
  · by_cases hq : Q.coeff k = 0
    · rw [hq, sub_zero]; exact hP k hp
    · exact (Nat.add_le_add_right (natDegree_sub_le _ _) k).trans (by
        have := hP k hp; have := hQ k hq; omega)

/-- **Reduction mod `F` keeps weights** (`F` monic of `y`-degree `n` and weight `n`). -/
theorem wtLe_modByMonic {F : K[X][X]} {n : ℕ} (hF : F.Monic) (hdeg : F.natDegree = n) (hFw : WtLe F n) :
    ∀ (P : K[X][X]) (m : ℕ), WtLe P m → WtLe (P %ₘ F) m := by
  intro P
  induction hd : P.natDegree using Nat.strong_induction_on generalizing P with
  | _ d ih =>
    intro m hP
    by_cases hlt : P.degree < F.degree
    · rw [(modByMonic_eq_self_iff hF).2 hlt]; exact hP
    have hP0 : P ≠ 0 := fun h => hlt (by
      rw [h, degree_zero]; exact bot_lt_iff_ne_bot.2 (by rw [Ne, degree_eq_bot]; exact hF.ne_zero))
    push_neg at hlt
    have hnd : n ≤ d := by
      rw [degree_eq_natDegree hF.ne_zero, degree_eq_natDegree hP0, hdeg, hd] at hlt
      exact_mod_cast hlt
    set c := P.leadingCoeff with hc
    have hc0 : c ≠ 0 := leadingCoeff_ne_zero.2 hP0
    have hcw : c.natDegree + d ≤ m := by
      have := hP P.natDegree (by rw [← leadingCoeff]; exact hc0)
      rw [← leadingCoeff, hd] at this
      exact this
    set T : K[X][X] := Polynomial.C c * X ^ (d - n) * F with hT
    have hTw : WtLe T m := by
      intro k hk
      rw [hT, mul_assoc, coeff_C_mul, coeff_X_pow_mul'] at hk ⊢
      split_ifs at hk ⊢ with hkn
      · have hF0 : F.coeff (k - (d - n)) ≠ 0 := right_ne_zero_of_mul hk
        have := hFw _ hF0
        exact (Nat.add_le_add_right natDegree_mul_le k).trans (by omega)
      · simp at hk
    have hTdeg : T.natDegree = d ∧ T.leadingCoeff = c := by
      have hm : (Polynomial.C c * X ^ (d - n)).leadingCoeff = c := by simp
      have hm0 : Polynomial.C c * X ^ (d - n) ≠ 0 := by simp [hc0]
      rw [hT, natDegree_mul hm0 hF.ne_zero, leadingCoeff_mul, hm, hF.leadingCoeff, mul_one,
        natDegree_C_mul_X_pow _ _ hc0, hdeg]
      exact ⟨by omega, rfl⟩
    have hmod : P %ₘ F = (P - T) %ₘ F := by
      have h1 : T %ₘ F = 0 := (modByMonic_eq_zero_iff_dvd hF).2 (dvd_mul_left _ _)
      rw [show (P - T) %ₘ F = (modByMonicHom F) (P - T) from rfl, map_sub, modByMonicHom_apply,
        modByMonicHom_apply, h1, sub_zero]
    rw [hmod]
    by_cases hPT : P - T = 0
    · rw [hPT, zero_modByMonic]; intro k hk; simp at hk
    have hlt' : (P - T).natDegree < d := by
      have := degree_sub_lt (p := P) (q := T)
        (by rw [degree_eq_natDegree hP0, degree_eq_natDegree (fun h => by simp [h] at hTdeg; exact hc0 hTdeg.2.symm),
          hTdeg.1, hd]) hP0 (by rw [hTdeg.2])
      rw [← hd]
      exact natDegree_lt_natDegree hPT this
    exact ih _ hlt' (P - T) rfl m (wtLe_sub hP hTw)

end Weight

end Risch.AlgC.M4.P7
