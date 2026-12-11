import Risch.AlgC.M4.P6.Tube
import Risch.AlgC.M4.HenselZpT

/-!
# ADR 0062 P6 (C, item (d)): the orders over a fibre sum to the resultant's multiplicity

Over an algebraically closed `k`, for `F` monic in `y` and smooth at every affine point, and `b` with
`Res_y(F, b) ≠ 0`: `Σ_{η : F(ξ, η) = 0} ordAff F b ξ η = mult_ξ Res_y(F, b)` (`fibre_sum`).

`F(ξ, y) = ∏ (y − η)^{m_η}` lifts to tubes over `k⟦t⟧` (Lemma 5's `FactorLift.liftMany`, stage 2 alone);
`Res(∏ R̄_η, ·) = ∏ Res(R̄_η, ·)` (Mathlib's `resultant_prod_left`); each tube counts the order at its point
(`tube_order_ram`, `tube_order_unram`); and `Res` commutes with the shift `x ↦ ξ + t` (`resultant_map_map`), whose
order at `t = 0` is the multiplicity (`order_shift`).
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P6

open Polynomial Risch.AlgC.M4

variable {k : Type} [Field k]

local notation "cc" => (PowerSeries.constantCoeff (R := k))

lemma φsh_eq_shiftS (ξ : k) (c : k[X]) : φsh ξ c = shiftS c ξ := by
  rw [φsh_eq, shiftS, coe_eval₂RingHom, aeval_def]; rfl

lemma φsh_injective (ξ : k) : Function.Injective (φsh ξ) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  by_contra h
  have := order_shift c ξ h
  rw [← φsh_eq_shiftS, hc, PowerSeries.order_zero] at this
  exact ENat.top_ne_coe _ this

/-- **The fibre sum.** -/
theorem fibre_sum [IsAlgClosed k] [DecidableEq k] (F : k[X][X]) (hmon : F.Monic)
    (hsm : ∀ ξ η, evalAt F ξ η = 0 → evalAt (dXL F) ξ η ≠ 0 ∨ evalAt (derivative F) ξ η ≠ 0)
    (b : k[X][X]) (hres : resultant F b ≠ 0) (ξ : k) :
    ∑ η ∈ (F.map (evalRingHom ξ)).roots.toFinset, ordAff F b ξ η =
      ((resultant F b).rootMultiplicity ξ : ℕ∞) := by
  set P := F.map (φsh ξ) with hPdef
  have hP : P.Monic := hmon.map _
  set F0 := F.map (evalRingHom ξ) with hF0def
  have hF0m : F0.Monic := hmon.map _
  set S := F0.roots.toFinset
  set gb : k → k[X] := fun η => (X - C η) ^ F0.rootMultiplicity η
  have hF0 : F0 = ∏ η ∈ S, gb η := by
    conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hF0m IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_multiset_map_count]
    exact Finset.prod_congr rfl fun η _ => by rw [count_roots]
  have hprod : P.map cc = ∏ η ∈ S, gb η := by rw [hPdef, shift_map_cc]; exact hF0
  have hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (gb i) (gb j) := fun i _ j _ hij =>
    (pairwise_coprime_X_sub_C (s := id) Function.injective_id hij).pow
  obtain ⟨Rf, hRf, hPprod⟩ := FactorLift.liftMany (Ideal.span {PowerSeries.X} : Ideal (PowerSeries k))
    PowerSeries.constantCoeff ker_constantCoeff_PS (fun a => ⟨PowerSeries.C a, by simp⟩) gb
    (fun η => (monic_X_sub_C η).pow _) S hcop P hP hprod
  -- each tube counts the order at its point
  have htube : ∀ η ∈ S, (resultant (Rf η) (b.map (φsh ξ))).order = ordAff F b ξ η := by
    intro η hη
    have hroot : F0.IsRoot η := (mem_roots hF0m.ne_zero).1 (Multiset.mem_toFinset.1 hη)
    have h0 : evalAt F ξ η = 0 := hroot
    have hfac : F.map (φsh ξ) = Rf η * ∏ η' ∈ S.erase η, Rf η' := by
      rw [← hPdef, hPprod, Finset.mul_prod_erase S Rf hη]
    have hTη : ((∏ η' ∈ S.erase η, Rf η').map cc).eval η ≠ 0 := by
      rw [Polynomial.map_prod, eval_prod, Finset.prod_ne_zero_iff]
      intro η' hη'
      rw [(hRf η' (Finset.mem_of_mem_erase hη')).2, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_ne_zero _ (sub_ne_zero.2 (Finset.ne_of_mem_erase hη').symm)
    have hm : 1 ≤ F0.rootMultiplicity η := (rootMultiplicity_pos hF0m.ne_zero).2 hroot
    by_cases hy : evalAt (derivative F) ξ η = 0
    · have hx := (hsm ξ η h0).resolve_right (not_not.2 hy)
      exact tube_order_ram F ξ η h0 hx hy (Rf η) _ (hRf η hη).1 hfac _ hm (hRf η hη).2 hTη b
    · have h1 : F0.rootMultiplicity η = 1 := by
        by_contra hne
        apply hy
        have hsq : (X - C η) ^ 2 ∣ F0 :=
          (pow_dvd_pow _ (by omega)).trans (pow_rootMultiplicity_dvd F0 η)
        have := eval_derivative_of_sq_dvd F0 η hsq
        rwa [hF0def, derivative_map] at this
      have hRq : (Rf η).map cc = (X - C η) ^ 1 := by rw [(hRf η hη).2]; simp only [gb, h1]
      exact tube_order_unram F ξ η h0 hy (Rf η) _ (hRf η hη).1 hfac hRq hTη b
  -- the resultant of the product, and the shift
  have hlc : ∏ η ∈ S, (Rf η).leadingCoeff ≠ 0 := by
    rw [Finset.prod_eq_one fun η hη => (hRf η hη).1.leadingCoeff]; exact one_ne_zero
  have hsplit : resultant P (b.map (φsh ξ)) = ∏ η ∈ S, resultant (Rf η) (b.map (φsh ξ)) := by
    rw [hPprod]; exact resultant_prod_left S Rf _ _ hlc le_rfl
  have hshift : resultant P (b.map (φsh ξ)) = φsh ξ (resultant F b) := by
    rw [hPdef, ← resultant_map_map, natDegree_map_eq_of_injective (φsh_injective ξ),
      natDegree_map_eq_of_injective (φsh_injective ξ)]
  rw [← Finset.sum_congr rfl htube, ← PowerSeries.order_prod, ← hsplit, hshift, φsh_eq_shiftS,
    order_shift _ ξ hres]

end Risch.AlgC.M4.P6
