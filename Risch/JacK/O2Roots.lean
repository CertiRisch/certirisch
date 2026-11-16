import Risch.JacK.O2Ev

/-!
# ADR 0027 K1b: roots of distinguished polynomials over `𝒪₂`

The copy of `DistRoots.lean` over `𝒪₂ = QP2.R`: roots of a distinguished polynomial lie in the open
unit disc, a unit constant coefficient keeps roots out, and with `P = Z·h` (Weierstrass) the roots
of `P` in the open disc are `Z`'s (`roots_dist_part`).
-/

open Polynomial

namespace Risch.JacK.O2

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

local notation "𝕂" => PadicAlgCl p

lemma norm_coeff_lt_of_mem_max {z : Q.R} (hz : z ∈ IsLocalRing.maximalIdeal Q.R) :
    ‖algebraMap Q.R 𝕂 z‖ < 1 :=
  (Q.mem_nonunits_iff' z).1 ((IsLocalRing.mem_maximalIdeal _).1 hz)

/-- **Roots of a distinguished polynomial lie in the open unit disc.** -/
theorem norm_lt_one_of_root_dist {Z : Polynomial Q.R}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) {β : 𝕂}
    (hβ : (Z.map (algebraMap Q.R 𝕂)).eval β = 0) : ‖β‖ < 1 := by
  by_contra hge
  push Not at hge
  set k := Z.natDegree
  have hev : (Z.map (algebraMap Q.R 𝕂)).eval β =
      β ^ k + ∑ i ∈ Finset.range k, algebraMap Q.R 𝕂 (Z.coeff i) * β ^ i := by
    rw [eval_map, eval₂_eq_sum_range, Finset.sum_range_succ, hZ.monic.coeff_natDegree, map_one,
      one_mul, add_comm]
  have hsmall : ‖∑ i ∈ Finset.range k, algebraMap Q.R 𝕂 (Z.coeff i) * β ^ i‖ < ‖β ^ k‖ := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk, Finset.sum_range_zero, norm_zero, pow_zero, norm_one]; exact zero_lt_one
    obtain ⟨i, hi, hmax⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range k) ⟨0, Finset.mem_range.2 hk⟩
      (fun i => algebraMap Q.R 𝕂 (Z.coeff i) * β ^ i)
    refine lt_of_le_of_lt hmax ?_
    rw [norm_mul, norm_pow, norm_pow]
    have h1 := norm_coeff_lt_of_mem_max (hZ.mem (Finset.mem_range.1 hi))
    have hk0 : 0 < ‖β‖ ^ k := pow_pos (by linarith) _
    calc ‖algebraMap Q.R 𝕂 (Z.coeff i)‖ * ‖β‖ ^ i
        ≤ ‖algebraMap Q.R 𝕂 (Z.coeff i)‖ * ‖β‖ ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hge (Finset.mem_range.1 hi).le)
            (norm_nonneg _)
      _ < 1 * ‖β‖ ^ k := mul_lt_mul_of_pos_right h1 hk0
      _ = ‖β‖ ^ k := one_mul _
  have hβk : ‖β ^ k‖ ≠ 0 := by
    rw [norm_pow]; exact pow_ne_zero _ (by linarith)
  have heq : ‖(Z.map (algebraMap Q.R 𝕂)).eval β‖ = ‖β ^ k‖ :=
    norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hβ, norm_zero] at heq
  exact hβk heq.symm

/-- **A unit constant coefficient keeps the roots out of the open unit disc.** -/
theorem one_le_norm_of_root_unit {h : Polynomial Q.R} (h0 : IsUnit (h.coeff 0)) {β : 𝕂}
    (hβ : (h.map (algebraMap Q.R 𝕂)).eval β = 0) : 1 ≤ ‖β‖ := by
  by_contra hlt
  push Not at hlt
  have hu : ‖algebraMap Q.R 𝕂 (h.coeff 0)‖ = 1 := by
    exact (Q.isUnit_iff _).1 h0
  set n := h.natDegree
  have hev : (h.map (algebraMap Q.R 𝕂)).eval β = algebraMap Q.R 𝕂 (h.coeff 0) +
      ∑ i ∈ Finset.range n, algebraMap Q.R 𝕂 (h.coeff (i + 1)) * β ^ (i + 1) := by
    rw [eval_map, eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]
  have hsmall : ‖∑ i ∈ Finset.range n, algebraMap Q.R 𝕂 (h.coeff (i + 1)) * β ^ (i + 1)‖ <
      ‖algebraMap Q.R 𝕂 (h.coeff 0)‖ := by
    rw [hu]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (C := ‖β‖) (norm_nonneg _) fun i _ => ?_) hlt
    rw [norm_mul, norm_pow]
    calc ‖algebraMap Q.R 𝕂 (h.coeff (i + 1))‖ * ‖β‖ ^ (i + 1) ≤ 1 * ‖β‖ ^ (i + 1) :=
          mul_le_mul_of_nonneg_right (Q.norm_le_one _) (by positivity)
      _ ≤ ‖β‖ := by
          rw [one_mul, pow_succ]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hlt.le)
  have heq : ‖(h.map (algebraMap Q.R 𝕂)).eval β‖ = ‖algebraMap Q.R 𝕂 (h.coeff 0)‖ :=
    norm_eq_of_sub_lt (by rw [hev, add_sub_cancel_left]; exact hsmall)
  rw [hβ, norm_zero, hu] at heq
  exact zero_ne_one heq

/-! ## The Weierstrass polynomial of a polynomial -/

local notation "ψ₂" => algebraMap Q.R 𝕂

/-- If a polynomial is `Z·h` with `Z` distinguished and `h` a power series, then `h` is a
polynomial (uniqueness of Weierstrass division). -/
theorem eq_mul_poly_of_dist {P Z : Polynomial Q.R}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) {h : PowerSeries Q.R}
    (hPh : (P : PowerSeries Q.R) = (Z : PowerSeries Q.R) * h) :
    ∃ q : Polynomial Q.R, (q : PowerSeries Q.R) = h ∧ P = Z * q := by
  set g : PowerSeries Q.R := (Z : PowerSeries Q.R)
  have hmap : g.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Q.R)) =
      (PowerSeries.X) ^ Z.natDegree := by
    rw [show g = (Z : PowerSeries Q.R) from rfl, ← Polynomial.polynomial_map_coe,
      hZ.map_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X]
  have hg : g.map (IsLocalRing.residue Q.R) ≠ 0 := by
    intro h0
    have h1 : g.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Q.R)) = 0 := h0
    rw [hmap] at h1
    exact pow_ne_zero _ PowerSeries.X_ne_zero h1
  have hord : (g.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal Q.R))).order.toNat =
      Z.natDegree := by
    rw [hmap, PowerSeries.order_X_pow]; rfl
  have H1 : (P : PowerSeries Q.R).IsWeierstrassDivision g h 0 :=
    ⟨by rw [degree_zero]; exact WithBot.bot_lt_coe _, by rw [hPh, Polynomial.coe_zero, add_zero]⟩
  have H2 : (P : PowerSeries Q.R).IsWeierstrassDivision g (P /ₘ Z : Polynomial Q.R) (P %ₘ Z) := by
    refine ⟨?_, ?_⟩
    · rw [hord]
      calc (P %ₘ Z).degree < Z.degree := degree_modByMonic_lt _ hZ.monic
        _ = Z.natDegree := degree_eq_natDegree hZ.monic.ne_zero
    · conv_lhs => rw [← modByMonic_add_div P Z]
      rw [Polynomial.coe_add, Polynomial.coe_mul]; ring
  obtain ⟨h1, h2⟩ := H1.elim hg H2
  refine ⟨P /ₘ Z, h1.symm, ?_⟩
  have := modByMonic_add_div P Z
  rw [← h2, zero_add] at this
  exact this.symm

/-- **The Weierstrass polynomial's roots are the roots in the open unit disc.** -/
theorem roots_dist_part {P Z : Polynomial Q.R}
    (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) {h : PowerSeries Q.R}
    (hh : IsUnit h) (hPh : (P : PowerSeries Q.R) = (Z : PowerSeries Q.R) * h) :
    (Z.map ψ₂).roots = (P.map ψ₂).roots.filter fun β => ‖β‖ < 1 := by
  obtain ⟨q, hq, hPq⟩ := eq_mul_poly_of_dist hZ hPh
  have hq0 : IsUnit (q.coeff 0) := by
    rw [← Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff, hq]
    exact hh.map _
  have hqne : q.map ψ₂ ≠ 0 := by
    intro h0
    have : (q.map ψ₂).coeff 0 = 0 := by rw [h0, coeff_zero]
    rw [coeff_map] at this
    have hu := hq0.map ψ₂
    rw [this] at hu; exact not_isUnit_zero hu
  have hZne : Z.map ψ₂ ≠ 0 := (hZ.monic.map ψ₂).ne_zero
  rw [hPq, Polynomial.map_mul, roots_mul (mul_ne_zero hZne hqne), Multiset.filter_add,
    Multiset.filter_eq_self.2, Multiset.filter_eq_nil.2, add_zero]
  · intro β hβ hlt
    exact absurd (one_le_norm_of_root_unit hq0 ((mem_roots hqne).1 hβ)) (not_le.2 hlt)
  · intro β hβ
    exact norm_lt_one_of_root_dist hZ ((mem_roots hZne).1 hβ)

end Risch.JacK.O2
