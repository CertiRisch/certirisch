import Risch.JacK.EvAt
import Risch.JacK.RedPoly
import Risch.JacK.NthRoot
import Risch.Jac.Disc.DerivRec

/-!
# ADR 0027 K3 (M-1): the zeros of `A + B·y` in a pair disc (rational centre)

In the disc of `x = c` (`c ∈ ℤ_p`) with the branch `Y ∈ ℤ_p⟦t⟧` (`Y² = f(c + t)`, `Y(0)` a unit),
`G = A(c + t) + B(c + t)·Y` has a Weierstrass factorization `G = Z·h`. If `A² − B²f = κ·U^N` over
`ℚ̄_p`, `A + B·V` vanishes at the roots of `U`, and `A`, `B` have no common root where `V ≠ 0`, then
`Z`'s roots are exactly the roots `α` of `U` in the disc on the `+` branch (`V(α) ≡ Y(0)`), shifted
by `c`, each `N` times (`pair_roots`). The `−` branch's roots are the zeros of `A − B·Y`.
-/

open Polynomial Valued

namespace Risch.JacK

open Risch.Jac.Padic

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

lemma aeval_sh (β : 𝕂) (c : ℤ_[p]) (A : ℤ_[p][X]) :
    aeval β (A.comp (X + C c)) = (A.map ψ).eval (β + ψ c) := by
  rw [aeval_comp, eval_map_algebraMap]
  simp

lemma evAt_sh {m : ℤ_[p][X]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) {β : 𝕂}
    (hβ : aeval β m = 0) (c : ℤ_[p]) (A : ℤ_[p][X]) :
    evAt m hm β hβ (sh c A) = (A.map ψ).eval (β + ψ c) := by
  rw [sh, evAt_coe, aeval_sh]

lemma norm_lt_one_of_aeval_dist {m : ℤ_[p][X]}
    (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) {β : 𝕂} (hβ : aeval β m = 0) :
    ‖β‖ < 1 :=
  norm_lt_one_of_root_dist hm (by rw [eval_map_algebraMap]; exact hβ)

/-- **The branch at a zero of `A + B·Y`**: at a root `β` of a distinguished divisor of
`A(c + t) + B(c + t)·Y`, the value `V(α)` (`α = c + β`, `V(α)² = f(α)`, `A(α) + B(α)V(α) = 0`,
`A`, `B` not both zero at `α`) is on `Y`'s branch: `V(α) ≡ Y(0)`. -/
theorem branch_of_root {f A B : ℤ_[p][X]} {c : ℤ_[p]} {Y : PowerSeries ℤ_[p]}
    (hY : Y ^ 2 = sh c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {m : ℤ_[p][X]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hdeg : 1 ≤ m.natDegree) {β : 𝕂} (hβ : aeval β m = 0)
    (hdvd : (m : PowerSeries ℤ_[p]) ∣ sh c A + sh c B * Y) {Vα : 𝕂}
    (hV : Vα ^ 2 = (f.map ψ).eval (β + ψ c))
    (hF2 : (A.map ψ).eval (β + ψ c) + (B.map ψ).eval (β + ψ c) * Vα = 0)
    (hF3 : Vα ≠ 0 → ¬((A.map ψ).eval (β + ψ c) = 0 ∧ (B.map ψ).eval (β + ψ c) = 0)) :
    ‖Vα - ψ (PowerSeries.constantCoeff Y)‖ < 1 := by
  have hβ1 := norm_lt_one_of_aeval_dist hm hβ
  set y := evAt m hm β hβ Y with hydef
  have hy2 : y ^ 2 = (f.map ψ).eval (β + ψ c) := by
    rw [hydef, ← map_pow, hY, evAt_sh]
  obtain ⟨hy1, hyr⟩ := evAt_integral hm hβ hβ1 hdeg Y
  rw [← hydef] at hy1 hyr
  have hG : (A.map ψ).eval (β + ψ c) + (B.map ψ).eval (β + ψ c) * y = 0 := by
    have := evAt_eq_zero_of_dvd hm hβ hdvd
    rwa [map_add, map_mul, evAt_sh, evAt_sh] at this
  have hY0n : ‖ψ (PowerSeries.constantCoeff Y)‖ = 1 := by
    rw [norm_algebraMap_zp]; exact PadicInt.isUnit_iff.1 hY0
  have hy0 : y ≠ 0 := by
    intro h0
    have : rd (ψ (PowerSeries.constantCoeff Y)) = 0 := by
      rw [← hyr, h0]; exact (rd_eq_zero_iff (by simp)).2 (by simp)
    rw [rd_eq_zero_iff hY0n.le, hY0n] at this
    exact lt_irrefl _ this
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hV.trans hy2.symm) with h | h
  · rw [h]
    exact (rd_eq_iff hy1 hY0n.le).1 hyr
  · exfalso
    have hVne : Vα ≠ 0 := by rw [h]; exact neg_ne_zero.2 hy0
    apply hF3 hVne
    have hB : (B.map ψ).eval (β + ψ c) = 0 := by
      have h2 : (2 : 𝕂) * ((B.map ψ).eval (β + ψ c) * Vα) = 0 := by
        linear_combination hF2 - hG + (B.map ψ).eval (β + ψ c) * h
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)).resolve_right hVne
    refine ⟨?_, hB⟩
    rw [hB, zero_mul, add_zero] at hF2; exact hF2

/-- The same on the other branch: a root of a distinguished divisor of `A − B·Y` has `V(α) ≡ −Y(0)`. -/
theorem branch_of_root' {f A B : ℤ_[p][X]} {c : ℤ_[p]} {Y : PowerSeries ℤ_[p]}
    (hY : Y ^ 2 = sh c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {m : ℤ_[p][X]} (hm : m.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hdeg : 1 ≤ m.natDegree) {β : 𝕂} (hβ : aeval β m = 0)
    (hdvd : (m : PowerSeries ℤ_[p]) ∣ sh c A - sh c B * Y) {Vα : 𝕂}
    (hV : Vα ^ 2 = (f.map ψ).eval (β + ψ c))
    (hF2 : (A.map ψ).eval (β + ψ c) + (B.map ψ).eval (β + ψ c) * Vα = 0)
    (hF3 : Vα ≠ 0 → ¬((A.map ψ).eval (β + ψ c) = 0 ∧ (B.map ψ).eval (β + ψ c) = 0)) :
    ‖Vα + ψ (PowerSeries.constantCoeff Y)‖ < 1 := by
  have h := branch_of_root (Y := -Y) (by rw [neg_sq, hY])
    (by rw [map_neg]; exact hY0.neg) hm hdeg hβ (by rwa [mul_neg, ← sub_eq_add_neg]) hV hF2 hF3
  rwa [map_neg, map_neg, sub_neg_eq_add] at h

/-- Roots of a shift, for a monic polynomial over `ℚ̄_p`. -/
lemma roots_comp_add {U : 𝕂[X]} (hU : U.Monic) (a : 𝕂) :
    (U.comp (X + C a)).roots = U.roots.map fun α => α - a := by
  have hsplit : U = (U.roots.map fun α => X - C α).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hU IsAlgClosed.card_roots_eq_natDegree).symm
  have hcomp : U.comp (X + C a) = ((U.roots.map fun α => α - a).map fun β => X - C β).prod := by
    conv_lhs => rw [hsplit]
    rw [multiset_prod_comp, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun α _ => ?_
    simp only [Function.comp_apply, sub_comp, X_comp, C_comp, C_sub]; ring
  rw [hcomp, roots_multiset_prod_X_sub_C]

/-- **The zeros of `A + B·Y` in a pair disc** (rational centre `c`). -/
theorem pair_roots (hp2 : p ≠ 2) {f A B : ℤ_[p][X]} {c : ℤ_[p]} {Y : PowerSeries ℤ_[p]}
    (hY : Y ^ 2 = sh c f) (hY0 : IsUnit (PowerSeries.constantCoeff Y))
    {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0) {N : ℕ}
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α)
    {Z Z' : ℤ_[p][X]} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    (hZ' : Z'.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p])) {h h' : PowerSeries ℤ_[p]}
    (hh : IsUnit h) (hh' : IsUnit h') (hG : sh c A + sh c B * Y = (Z : PowerSeries ℤ_[p]) * h)
    (hG' : sh c A - sh c B * Y = (Z' : PowerSeries ℤ_[p]) * h') :
    (Z.map ψ).roots = N • ((U.roots.filter fun α =>
      ‖α - ψ c‖ < 1 ∧ ‖V.eval α - ψ (PowerSeries.constantCoeff Y)‖ < 1).map fun α => α - ψ c) := by
  classical
  set y0 := ψ (PowerSeries.constantCoeff Y)
  -- the norm in the disc
  set P' := (A ^ 2 - B ^ 2 * f).comp (X + C c)
  have hnorm : (P' : PowerSeries ℤ_[p]) = ((Z * Z' : ℤ_[p][X]) : PowerSeries ℤ_[p]) * (h * h') := by
    have e1 : (P' : PowerSeries ℤ_[p]) = sh c (A ^ 2 - B ^ 2 * f) := rfl
    rw [e1, sh_sub, sh_mul, pow_two, pow_two, sh_mul, sh_mul, ← hY, Polynomial.coe_mul,
      show sh c A * sh c A - sh c B * sh c B * Y ^ 2 =
        (sh c A + sh c B * Y) * (sh c A - sh c B * Y) by ring, hG, hG']
    ring
  have hroots := roots_dist_part (hZ.mul hZ') (hh.mul hh') hnorm
  have hP'map : P'.map ψ = C κ * (U.comp (X + C (ψ c))) ^ N := by
    rw [map_comp, hF1, Polynomial.map_add, map_X, map_C, mul_comp, C_comp, pow_comp]
  have hUc : (U.comp (X + C (ψ c))).Monic := by
    refine Monic.comp hU (monic_X_add_C _) ?_
    rw [natDegree_X_add_C]; exact one_ne_zero
  rw [hP'map, roots_C_mul _ hκ, roots_pow, roots_comp_add hU, Multiset.filter_nsmul,
    Multiset.filter_map] at hroots
  have hZne : Z.map ψ ≠ 0 := (hZ.monic.map ψ).ne_zero
  have hZ'ne : Z'.map ψ ≠ 0 := (hZ'.monic.map ψ).ne_zero
  rw [Polynomial.map_mul, roots_mul (mul_ne_zero hZne hZ'ne)] at hroots
  set D := U.roots.filter fun α => ‖α - ψ c‖ < 1
  -- the branch predicate
  set Pp : 𝕂 → Prop := fun β => ‖V.eval (β + ψ c) - y0‖ < 1
  have hmemD : ∀ β ∈ (Z.map ψ).roots + (Z'.map ψ).roots, β + ψ c ∈ U.roots := by
    intro β hβ
    rw [hroots] at hβ
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_mem_nsmul hβ)
    rw [sub_add_cancel]
    exact (Multiset.mem_filter.1 hα).1
  have hdegZ : ∀ {W : ℤ_[p][X]}, W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) →
      ∀ β ∈ (W.map ψ).roots, 1 ≤ W.natDegree := by
    intro W hW β hβ
    by_contra h0
    push Not at h0
    have hW1 : W = 1 := eq_one_of_monic_natDegree_zero hW.monic (by omega)
    rw [hW1, Polynomial.map_one, roots_one] at hβ
    exact Multiset.notMem_zero _ hβ
  have hplus : ∀ β ∈ (Z.map ψ).roots, Pp β := by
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
    rw [norm_algebraMap_zp]; exact PadicInt.isUnit_iff.1 hY0
  have hminus : ∀ β ∈ (Z'.map ψ).roots, ¬ Pp β := by
    intro β hβ hP
    have hα := hmemD β (Multiset.mem_add.2 (Or.inr hβ))
    have hβ' : aeval β Z' = 0 := by
      rw [← eval_map_algebraMap]; exact (mem_roots hZ'ne).1 hβ
    have hm := branch_of_root' hY hY0 hZ' (hdegZ hZ' β hβ) hβ' ⟨h', by rw [hG']⟩
      (hF4 _ hα) (hF2 _ hα) (hF3 _ hα)
    have : ‖(2 : 𝕂) * y0‖ < 1 := by
      have e : (2 : 𝕂) * y0 = (V.eval (β + ψ c) + y0) - (V.eval (β + ψ c) - y0) := by ring
      rw [e]
      have := IsUltrametricDist.norm_add_le_max (V.eval (β + ψ c) + y0) (-(V.eval (β + ψ c) - y0))
      rw [norm_neg, ← sub_eq_add_neg] at this
      exact lt_of_le_of_lt this (max_lt hm hP)
    rw [norm_mul, h2, hy0n, mul_one] at this
    exact lt_irrefl _ this
  -- split the multiset by the branch
  have hsplit : (Z.map ψ).roots = ((Z.map ψ).roots + (Z'.map ψ).roots).filter Pp := by
    rw [Multiset.filter_add, Multiset.filter_eq_self.2 hplus, Multiset.filter_eq_nil.2 hminus,
      add_zero]
  rw [hsplit, hroots, Multiset.filter_nsmul, Multiset.filter_map, Multiset.filter_filter]
  congr 2
  refine Multiset.filter_congr fun α _ => ?_
  simp only [Function.comp_apply, Pp, sub_add_cancel]
  exact and_comm

end Risch.JacK

/-! ## The `N`-th root of the zero polynomial -/

namespace Risch.JacK

open Polynomial Valued

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)

lemma reverse_pow_of_domain {R : Type*} [Semiring R] [NoZeroDivisors R] (f : R[X]) (N : ℕ) :
    (f ^ N).reverse = f.reverse ^ N := by
  induction N with
  | zero => rw [pow_zero, pow_zero, show (1 : R[X]) = C 1 from C_1.symm, reverse_C]
  | succ N ih => rw [pow_succ, reverse_mul_of_domain, ih, pow_succ]

lemma reverse_map_inj {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (hf : Function.Injective f) (q : R[X]) : (q.map f).reverse = q.reverse.map f := by
  rw [reverse, reverse, natDegree_map_eq_of_injective hf, reflect_map]

lemma psi_injective : Function.Injective ψ := by
  intro a b h
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂,
    IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂 b] at h
  exact Subtype.ext ((algebraMap ℚ_[p] 𝕂).injective h)

/-- A product of `X − β` over points of the open unit disc: integral, and `≡ Xᵏ` mod `𝓂`. -/
lemma prod_X_sub_disc {R : Multiset 𝕂} (hR : ∀ β ∈ R, ‖β‖ < 1) (n : ℕ) :
    ‖((R.map fun β => X - C β).prod).coeff n‖ ≤ 1 ∧
      (n < R.card → ‖((R.map fun β => X - C β).prod).coeff n‖ < 1) := by
  set W' : 𝒪[𝕂][X] := (R.map fun β => X - C (lift β)).prod
  have hW : (R.map fun β => X - C β).prod = W'.map (algebraMap 𝒪[𝕂] 𝕂) := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun β hβ => ?_
    simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
    rw [show algebraMap 𝒪[𝕂] 𝕂 (lift β) = (lift β : 𝕂) from rfl, lift_coe (hR β hβ).le]
  have hred : W'.map resK = X ^ R.card := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    have : ∀ β ∈ R, ((Polynomial.map resK) ∘ fun β => X - C (lift β)) β = X := by
      intro β hβ
      simp only [Function.comp_apply, Polynomial.map_sub, map_X, map_C]
      rw [show resK (lift β) = rd β from rfl, (rd_eq_zero_iff (hR β hβ).le).2 (hR β hβ), C_0,
        sub_zero]
    rw [Multiset.map_congr rfl this, Multiset.map_const', Multiset.prod_replicate]
  rw [hW]
  refine ⟨norm_coeff_map_le _ _, fun hn => ?_⟩
  rw [← rd_eq_zero_iff (norm_coeff_map_le _ _), rd_coeff_map, hred, coeff_X_pow,
    if_neg (by omega)]

/-- **The `N`-th root of the zero polynomial is over `ℤ_p`.** -/
theorem exists_root_poly {Z : ℤ_[p][X]} (hZ : Z.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]))
    {N : ℕ} (hN : 1 ≤ N) {R : Multiset 𝕂} (hR : (Z.map ψ).roots = N • R) :
    ∃ W : ℤ_[p][X], W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ Z = W ^ N ∧
      (W.map ψ).roots = R := by
  have hZne : Z.map ψ ≠ 0 := (hZ.monic.map ψ).ne_zero
  have hRdisc : ∀ β ∈ R, ‖β‖ < 1 := by
    intro β hβ
    have : β ∈ (Z.map ψ).roots := by
      rw [hR]; exact (Multiset.mem_nsmul_of_ne_zero (by omega)).2 hβ
    exact norm_lt_one_of_root_dist hZ ((mem_roots hZne).1 this)
  set WK := (R.map fun β => X - C β).prod with hWK
  have hWKm : WK.Monic := monic_multiset_prod_of_monic _ _ fun β _ => monic_X_sub_C β
  have hsplitZ : Z.map ψ = WK ^ N := by
    have h1 := (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hZ.monic.map ψ)
      IsAlgClosed.card_roots_eq_natDegree).symm
    rw [h1, hR, Multiset.map_nsmul, Multiset.prod_nsmul]
  -- descent: the coefficients of `WK` lie in `ℚ_p`
  set ι := algebraMap ℚ_[p] 𝕂
  have hdesc : ∀ n, WK.coeff n ∈ Set.range ι := by
    set rev := WK.reverse
    set w : PowerSeries 𝕂 := (rev : PowerSeries 𝕂) - 1
    have hw0 : PowerSeries.constantCoeff w = 0 := by
      rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        coeff_zero_reverse, hWKm.leadingCoeff, map_one, sub_self]
    have hz : (1 + w) ^ N = PowerSeries.map ι
        ((Z.reverse.map (algebraMap ℤ_[p] ℚ_[p]) : ℚ_[p][X]) : PowerSeries ℚ_[p]) := by
      rw [add_sub_cancel, ← Polynomial.coe_pow, ← reverse_pow_of_domain, ← hsplitZ,
        reverse_map_inj ψ psi_injective, ← Polynomial.polynomial_map_coe, Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq]
    have hc := descend_pow ι hN hw0 hz
    have hrev : ∀ m, rev.coeff m ∈ Set.range ι := by
      intro m
      have h1 := hc m
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_one] at h1
      obtain ⟨a, ha⟩ := h1
      refine ⟨a + if m = 0 then 1 else 0, ?_⟩
      rw [map_add, ha, apply_ite ι, map_one, map_zero]; ring
    intro n
    by_cases hn : n ≤ WK.natDegree
    · have := hrev (WK.natDegree - n)
      rwa [coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hn] at this
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hn)]; exact ⟨0, map_zero ι⟩
  have hlift : WK ∈ lifts ψ := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨q, hq⟩ := hdesc n
    have hq1 : ‖q‖ ≤ 1 := by
      rw [← norm_algebraMap' 𝕂 q, hq]; exact (prod_X_sub_disc hRdisc n).1
    refine ⟨⟨q, hq1⟩, ?_⟩
    have e := IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] 𝕂 ⟨q, hq1⟩
    rw [e]; exact hq
  obtain ⟨W, hWmap, -, hWmon⟩ := lifts_and_degree_eq_and_monic hlift hWKm
  have hZW : Z = W ^ N := by
    apply map_injective ψ psi_injective
    rw [Polynomial.map_pow, hWmap, hsplitZ]
  have hdeg : W.natDegree = R.card := by
    rw [← natDegree_map_eq_of_injective psi_injective, hWmap, hWK,
      natDegree_multiset_prod_of_monic _ fun q hq => by
        obtain ⟨β, -, rfl⟩ := Multiset.mem_map.1 hq; exact monic_X_sub_C β]
    simp
  refine ⟨W, ⟨⟨fun {n} hn => ?_⟩, hWmon⟩, hZW, ?_⟩
  · have := (prod_X_sub_disc hRdisc n).2 (by omega)
    rw [← hWK, ← hWmap, coeff_map, norm_algebraMap_zp] at this
    exact (IsLocalRing.mem_maximalIdeal _).2 (PadicInt.mem_nonunits.2 this)
  · rw [hWmap, roots_multiset_prod_X_sub_C]

end Risch.JacK
