import Risch.JacK.O2Roots
import Risch.JacK.PairDisc

/-!
# ADR 0027 K1b (M-1, review L-4): the zeros of `A + B·Y` in a conjugate-pair disc

The copy of `PairDisc.lean`'s `pair_roots` over `𝒪₂ = QP2.R`: at a pair centre `c` whose `y`-values
are conjugate over `F_{p²}`, the branch `Y = √a·Y₀` lies in `𝒪₂⟦t⟧`, and the Weierstrass polynomial
`Z` (over `𝒪₂`) of `A(c + t) + B(c + t)·Y` has as roots exactly the `+`-branch roots of `U` in the
disc (shifted by `c`), each `N` times (`conj_pair_roots`).
-/

open Polynomial Valued

namespace Risch.JacK.O2

open Risch.Jac.Padic (sh sh_add sh_sub sh_mul)
open Risch.JacK (rd rd_add rd_eq_zero_iff rd_eq_iff norm_eq_one_of_rd_ne_zero rd_natCast
  roots_comp_add)

variable {p : ℕ} [hp : Fact p.Prime] {Q : QP2 p}

local notation "𝕂" => PadicAlgCl p
local notation "ψ₂" => algebraMap Q.R (PadicAlgCl p)

lemma aeval_sh2 (β : 𝕂) (c : Q.R) (A : Polynomial Q.R) :
    aeval β (A.comp (X + C c)) = (A.map ψ₂).eval (β + ψ₂ c) := by
  rw [aeval_comp, eval_map_algebraMap]
  simp

lemma evAt2_sh {m : Polynomial Q.R} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) {β : 𝕂}
    (hβ : aeval β m = 0) (c : Q.R) (A : Polynomial Q.R) :
    evAt2 m hm β hβ (sh c A) = (A.map ψ₂).eval (β + ψ₂ c) := by
  rw [sh, evAt2_coe, aeval_sh2]

lemma norm_lt_one_of_aeval_dist {m : Polynomial Q.R}
    (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) {β : 𝕂} (hβ : aeval β m = 0) :
    ‖β‖ < 1 :=
  norm_lt_one_of_root_dist hm (by rw [eval_map_algebraMap]; exact hβ)

/-- **The branch at a zero of `A + B·Y`**: at a root `β` of a distinguished divisor of
`A(c + t) + B(c + t)·Y`, the value `V(α)` (`α = c + β`, `V(α)² = f(α)`, `A(α) + B(α)V(α) = 0`,
`A`, `B` not both zero at `α`) is on `Y`'s branch: `V(α) ≡ Y(0)`. -/
theorem branch_of_root {f A B : Polynomial Q.R} {c : Q.R} {Y : PowerSeries Q.R}
    (hY : Y ^ 2 = sh c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {m : Polynomial Q.R} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    (hdeg : 1 ≤ m.natDegree) {β : 𝕂} (hβ : aeval β m = 0)
    (hdvd : (m : PowerSeries Q.R) ∣ sh c A + sh c B * Y) {Vα : 𝕂}
    (hV : Vα ^ 2 = (f.map ψ₂).eval (β + ψ₂ c))
    (hF2 : (A.map ψ₂).eval (β + ψ₂ c) + (B.map ψ₂).eval (β + ψ₂ c) * Vα = 0)
    (hF3 : Vα ≠ 0 → ¬((A.map ψ₂).eval (β + ψ₂ c) = 0 ∧ (B.map ψ₂).eval (β + ψ₂ c) = 0)) :
    ‖Vα - ψ₂ (PowerSeries.constantCoeff Y)‖ < 1 := by
  have hβ1 := norm_lt_one_of_aeval_dist hm hβ
  set y := evAt2 m hm β hβ Y with hydef
  have hy2 : y ^ 2 = (f.map ψ₂).eval (β + ψ₂ c) := by
    rw [hydef, ← map_pow, hY, evAt2_sh]
  obtain ⟨hy1, hyr⟩ := evAt2_integral hm hβ hβ1 hdeg Y
  rw [← hydef] at hy1 hyr
  have hG : (A.map ψ₂).eval (β + ψ₂ c) + (B.map ψ₂).eval (β + ψ₂ c) * y = 0 := by
    have := evAt2_eq_zero_of_dvd hm hβ hdvd
    rwa [map_add, map_mul, evAt2_sh, evAt2_sh] at this
  have hY0n : ‖ψ₂ (PowerSeries.constantCoeff Y)‖ = 1 := by
    exact (Q.isUnit_iff _).1 hY0
  have hy0 : y ≠ 0 := by
    intro h0
    have : rd (ψ₂ (PowerSeries.constantCoeff Y)) = 0 := by
      rw [← hyr, h0]; exact (rd_eq_zero_iff (by simp)).2 (by simp)
    rw [rd_eq_zero_iff hY0n.le, hY0n] at this
    exact lt_irrefl _ this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hV.trans hy2.symm) with h | h
  · rw [h]
    exact (rd_eq_iff hy1 hY0n.le).1 hyr
  · exfalso
    have hVne : Vα ≠ 0 := by rw [h]; exact neg_ne_zero.2 hy0
    apply hF3 hVne
    have hB : (B.map ψ₂).eval (β + ψ₂ c) = 0 := by
      have h2 : (2 : 𝕂) * ((B.map ψ₂).eval (β + ψ₂ c) * Vα) = 0 := by
        linear_combination hF2 - hG + (B.map ψ₂).eval (β + ψ₂ c) * h
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)).resolve_right hVne
    refine ⟨?_, hB⟩
    rw [hB, zero_mul, add_zero] at hF2; exact hF2

/-- The same on the other branch: a root of a distinguished divisor of `A − B·Y` has `V(α) ≡ −Y(0)`. -/
theorem branch_of_root' {f A B : Polynomial Q.R} {c : Q.R} {Y : PowerSeries Q.R}
    (hY : Y ^ 2 = sh c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {m : Polynomial Q.R} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    (hdeg : 1 ≤ m.natDegree) {β : 𝕂} (hβ : aeval β m = 0)
    (hdvd : (m : PowerSeries Q.R) ∣ sh c A - sh c B * Y) {Vα : 𝕂}
    (hV : Vα ^ 2 = (f.map ψ₂).eval (β + ψ₂ c))
    (hF2 : (A.map ψ₂).eval (β + ψ₂ c) + (B.map ψ₂).eval (β + ψ₂ c) * Vα = 0)
    (hF3 : Vα ≠ 0 → ¬((A.map ψ₂).eval (β + ψ₂ c) = 0 ∧ (B.map ψ₂).eval (β + ψ₂ c) = 0)) :
    ‖Vα + ψ₂ (PowerSeries.constantCoeff Y)‖ < 1 := by
  have h := branch_of_root (Y := -Y) (by rw [neg_sq, hY])
    (by rw [map_neg]; exact hY0.neg) hm hdeg hβ (by rwa [mul_neg, ← sub_eq_add_neg]) hV hF2 hF3
  rwa [map_neg, map_neg, sub_neg_eq_add] at h

/-- **The zeros of `A + B·Y` in a pair disc** (rational centre `c`). -/
theorem conj_pair_roots (hp2 : p ≠ 2) {f A B : Polynomial Q.R} {c : Q.R} {Y : PowerSeries Q.R}
    (hY : Y ^ 2 = sh c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0) {N : ℕ}
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ₂ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ₂).eval α + (B.map ψ₂).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ₂).eval α = 0 ∧ (B.map ψ₂).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ₂).eval α)
    {Z Z' : Polynomial Q.R} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R))
    (hZ' : Z'.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R)) {h h' : PowerSeries Q.R}
    (hh : IsUnit h) (hh' : IsUnit h') (hG : sh c A + sh c B * Y = (Z : PowerSeries Q.R) * h)
    (hG' : sh c A - sh c B * Y = (Z' : PowerSeries Q.R) * h') :
    (Z.map ψ₂).roots = N • ((U.roots.filter fun α =>
      ‖α - ψ₂ c‖ < 1 ∧ ‖V.eval α - ψ₂ (PowerSeries.constantCoeff Y)‖ < 1).map fun α => α - ψ₂ c) := by
  classical
  set y0 := ψ₂ (PowerSeries.constantCoeff Y)
  -- the norm in the disc
  set P' := (A ^ 2 - B ^ 2 * f).comp (X + C c)
  have hnorm : (P' : PowerSeries Q.R) = ((Z * Z' : Polynomial Q.R) : PowerSeries Q.R) * (h * h') := by
    have e1 : (P' : PowerSeries Q.R) = sh c (A ^ 2 - B ^ 2 * f) := rfl
    rw [e1, sh_sub, sh_mul, pow_two, pow_two, sh_mul, sh_mul, ← hY, Polynomial.coe_mul,
      show sh c A * sh c A - sh c B * sh c B * Y ^ 2 =
        (sh c A + sh c B * Y) * (sh c A - sh c B * Y) by ring, hG, hG']
    ring
  have hroots := roots_dist_part (hZ.mul hZ') (hh.mul hh') hnorm
  have hP'map : P'.map ψ₂ = C κ * (U.comp (X + C (ψ₂ c))) ^ N := by
    rw [map_comp, hF1, Polynomial.map_add, map_X, map_C, mul_comp, C_comp, pow_comp]
  have hUc : (U.comp (X + C (ψ₂ c))).Monic := by
    refine Monic.comp hU (monic_X_add_C _) ?_
    rw [natDegree_X_add_C]; exact one_ne_zero
  rw [hP'map, roots_C_mul _ hκ, roots_pow, roots_comp_add hU, Multiset.filter_nsmul,
    Multiset.filter_map] at hroots
  have hZne : Z.map ψ₂ ≠ 0 := (hZ.monic.map ψ₂).ne_zero
  have hZ'ne : Z'.map ψ₂ ≠ 0 := (hZ'.monic.map ψ₂).ne_zero
  rw [Polynomial.map_mul, roots_mul (mul_ne_zero hZne hZ'ne)] at hroots
  set D := U.roots.filter fun α => ‖α - ψ₂ c‖ < 1
  -- the branch predicate
  set Pp : 𝕂 → Prop := fun β => ‖V.eval (β + ψ₂ c) - y0‖ < 1
  have hmemD : ∀ β ∈ (Z.map ψ₂).roots + (Z'.map ψ₂).roots, β + ψ₂ c ∈ U.roots := by
    intro β hβ
    rw [hroots] at hβ
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul hβ)
    rw [sub_add_cancel]
    exact (Multiset.mem_filter.1 hα).1
  have hdegZ : ∀ {W : Polynomial Q.R}, W.IsDistinguishedAt (IsLocalRing.maximalIdeal Q.R) →
      ∀ β ∈ (W.map ψ₂).roots, 1 ≤ W.natDegree := by
    intro W hW β hβ
    by_contra h0
    push Not at h0
    have hW1 : W = 1 := eq_one_of_monic_natDegree_zero hW.monic (by omega)
    rw [hW1, Polynomial.map_one, roots_one] at hβ
    exact Multiset.notMem_zero _ hβ
  have hplus : ∀ β ∈ (Z.map ψ₂).roots, Pp β := by
    intro β hβ
    have hα := hmemD β (Multiset.mem_add.2 (Or.inl hβ))
    have hβ' : aeval β Z = 0 := by
      rw [← eval_map_algebraMap]; exact (mem_roots hZne).1 hβ
    exact branch_of_root hY hY0 hZ (hdegZ hZ β hβ) hβ' ⟨h, hG.symm ▸ (by rw [mul_comm]) ⟩
      (hF4 _ hα) (hF2 _ hα) (hF3 _ hα)
  have h2 : ‖(2 : 𝕂)‖ = 1 := by
    have hn : ‖((2 : ℕ) : 𝕂)‖ ≤ 1 := norm_natCast_le 2
    refine (by exact_mod_cast norm_eq_one_of_rd_ne_zero hn (by
      rw [rd_natCast]
      intro h0
      rw [CharP.cast_eq_zero_iff 𝓀[𝕂] p] at h0
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 h0)))
  have hy0n : ‖y0‖ = 1 := by
    exact (Q.isUnit_iff _).1 hY0
  have hminus : ∀ β ∈ (Z'.map ψ₂).roots, ¬ Pp β := by
    intro β hβ hP
    have hα := hmemD β (Multiset.mem_add.2 (Or.inr hβ))
    have hβ' : aeval β Z' = 0 := by
      rw [← eval_map_algebraMap]; exact (mem_roots hZ'ne).1 hβ
    have hm := branch_of_root' hY hY0 hZ' (hdegZ hZ' β hβ) hβ' ⟨h', by rw [hG']⟩
      (hF4 _ hα) (hF2 _ hα) (hF3 _ hα)
    have : ‖(2 : 𝕂) * y0‖ < 1 := by
      have e : (2 : 𝕂) * y0 = (V.eval (β + ψ₂ c) + y0) - (V.eval (β + ψ₂ c) - y0) := by ring
      rw [e]
      have := IsUltrametricDist.norm_add_le_max (V.eval (β + ψ₂ c) + y0) (-(V.eval (β + ψ₂ c) - y0))
      rw [norm_neg, ← sub_eq_add_neg] at this
      exact lt_of_le_of_lt this (max_lt hm hP)
    rw [norm_mul, h2, hy0n, mul_one] at this
    exact lt_irrefl _ this
  -- split the multiset by the branch
  have hsplit : (Z.map ψ₂).roots = ((Z.map ψ₂).roots + (Z'.map ψ₂).roots).filter Pp := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 hplus, Multiset.filter_eq_nil.2 hminus,
      add_zero]
  rw [hsplit, hroots, Multiset.filter_nsmul, Multiset.filter_map, Multiset.filter_filter]
  congr 2
  refine Multiset.filter_congr fun α _ => ?_
  simp only [Function.comp_apply, Pp, sub_add_cancel]
  exact and_comm

end Risch.JacK.O2
