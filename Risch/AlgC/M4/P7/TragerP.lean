import Risch.AlgC.M4.P7.ResDivInfThm
import Risch.AlgC.M4.P7.DescP
import Risch.AlgC.M1.TragerSuper
import Risch.AlgC.M1.RunNE

/-!
# ADR 0062 P7 (D): Trager's step on class P (`trager_P`, internal)

* `trager_of_any`: M1's `trager_super_of` for any integrand `r` (its proof never uses `r`'s form).
* `embR_eq_toFF`, `res_unseen_P`: at a place of `L` that sees nothing of `F`, `g` has residue `0`.
* `trager_P`: an elementary integral with rational residues gives `u` with `ord u = e·M·D(P)` over every place,
  `D = wdivFun` of `resDivP`'s support and multiplicities (P7-S5), and `ord u = 0` where nothing is seen.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P7

open Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Polynomial Laurent CompPoly Risch.AlgC Risch.AlgC.M1
open scoped Differential Risch

section Any

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **Trager's step for any integrand** (M1's `trager_super_of`, whose proof never uses `r`'s form). -/
theorem trager_of_any {inp : AlgInput}
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (r : L)
    (hr : ∀ p : DPlace Ck L, p.res r ∈ Set.range (algebraMap ℚ Ck))
    (hel : Risch.HasElementaryIntegralAnyConstants L r) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : Ck) = (m : Ck) * p.res r := by
  classical
  obtain ⟨ι, _, cc, hcc, u, v, hf⟩ := liouville_anyConstants (constantsAlgClosed_of R.const R.constants) hel
  choose γ hγ using fun i => R.constants (cc i) (hcc i)
  set u' : ι → L := fun i => if u i = 0 then 1 else u i with hu'def
  have hu' : ∀ i, u' i ≠ 0 := fun i => by
    simp only [hu'def]; split_ifs with h
    · exact one_ne_zero
    · exact h
  have hlu : ∀ i, Differential.logDeriv (u' i) = Differential.logDeriv (u i) := fun i => by
    simp only [hu'def]; split_ifs with h
    · rw [h, Differential.logDeriv_one, Differential.logDeriv_zero]
    · rfl
  have hfF : r = ∑ i, algebraMap Ck L (γ i) * Differential.logDeriv (u' i) + v′ := by
    rw [hf]; congr 1; apply Finset.sum_congr rfl; intro i _
    rw [hlu i, hγ i]
  -- the residues as `Σ γᵢ ord uᵢ`
  have hres : ∀ q : DPlace Ck L, q.res r = ∑ i, γ i * (((q.φ (u' i)).order : ℤ) : Ck) := fun q => by
    rw [hfF, DPlace.res_add, DPlace.res_deriv, add_zero, DPlace.res_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [DPlace.res_const_mul]
    congr 1
    show q.res ((u' i)′ / u' i) = _
    rw [q.res_logDeriv (hu' i)]
  -- a `ℚ`-linear functional with `λ 1 = 1`
  obtain ⟨ℓ₀, hℓ₀⟩ : ∃ f : Module.Dual ℚ Ck, f 1 ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℚ (1 : Ck)).1 hall)
  set ℓ : Module.Dual ℚ Ck := (ℓ₀ 1)⁻¹ • ℓ₀ with hℓdef
  have hℓ1 : ℓ 1 = 1 := by rw [hℓdef, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hℓ₀]
  have hℓq : ∀ q : ℚ, ℓ (algebraMap ℚ Ck q) = q := fun q => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hℓ1, smul_eq_mul, mul_one]
  have hℓint : ∀ n : ℤ, ∀ z : Ck, ℓ ((n : Ck) * z) = n * ℓ z := fun n z => by
    rw [show ((n : Ck) * z) = (n : ℚ) • z by rw [Rat.smul_def]; push_cast; rfl, map_smul, smul_eq_mul]
  -- a common denominator of the `λ(γᵢ)`
  obtain ⟨D, hD, hn⟩ := exists_common_den Finset.univ fun i => ℓ (γ i)
  choose nn hnn using fun i => hn i (Finset.mem_univ i)
  refine ⟨D, ∏ i, u' i ^ nn i, hD, Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu' i), fun p => ?_⟩
  obtain ⟨q, hq⟩ := hr p
  -- apply `λ` to `res_p r = Σ γᵢ ord uᵢ`
  have hℓres : q = ∑ i, (((p.φ (u' i)).order : ℤ) : ℚ) * ℓ (γ i) := by
    have h := congrArg ℓ (hq.trans (hres p))
    rw [hℓq, map_sum] at h
    rw [h]; apply Finset.sum_congr rfl; intro i _
    rw [mul_comm (γ i), hℓint]
  have hord : (p.φ (∏ i, u' i ^ nn i)).order = ∑ i, nn i * (p.φ (u' i)).order := by
    rw [map_prod, order_prod' _ _ fun i _ => by rw [map_zpow₀]; exact zpow_ne_zero _ ((_root_.map_ne_zero _).2 (hu' i))]
    apply Finset.sum_congr rfl; intro i _
    rw [map_zpow₀, order_zpow' ((_root_.map_ne_zero _).2 (hu' i))]
  rw [hord, ← hq]
  have hQ : ((∑ i, nn i * (p.φ (u' i)).order : ℤ) : ℚ) = (D : ℚ) * q := by
    rw [hℓres, Finset.mul_sum]; push_cast
    apply Finset.sum_congr rfl; intro i _
    rw [hnn i]; ring
  have := congrArg (algebraMap ℚ Ck) hQ
  simpa [map_intCast] using this

end Any

section P

variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L] {inp : AlgInput}


/-- The integrand is in `embR (FF C)`. -/
theorem exists_embR_gVal [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) :
    ∃ a : FF inp.C, embR R a = R.gVal := by
  refine ⟨(∑ i ∈ Finset.range inp.num.length, algebraMap ℚ[X] (FF inp.C) (CPolynomial.toPoly (inp.num.getD i 0)) *
      yF inp.C ^ i) / algebraMap ℚ[X] (FF inp.C) (CPolynomial.toPoly inp.den), ?_⟩
  rw [map_div₀, map_sum, AlgReal.gVal]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, embR_y, embR_ιA, aeval_def]; rfl
  · rw [embR_ιA, aeval_def]; rfl

/-- **At a place that sees nothing of `F`, `g` has residue `0`** (M1's `res_unseen₀` for the whole integrand). -/
theorem res_unseen_P (hC : ClassP inp.C) [Fact (Irreducible inp.C.toPolyK)] (R : AlgReal inp Ck L) (q : DPlace Ck L)
    (hq : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) : q.res R.gVal = 0 := by
  have hx0 : R.x ≠ 0 := fun h => by
    have := R.x_deriv; rw [h, map_zero] at this; exact zero_ne_one this
  have hxF0 : xF inp.C ≠ 0 := fun h => hx0 (by rw [← embR_x R, h, map_zero])
  have hNNx : NN (q.φ R.x) := Or.inr (by rw [← embR_x R, hq _ hxF0])
  have hw : q.w = ld (q.φ R.x) := by
    have := q.deriv R.x
    rw [R.x_deriv, map_one, one_mul] at this
    exact this.symm
  have hNNw : NN q.w := by
    rw [hw]
    by_cases h : ld (q.φ R.x) = 0
    · exact Or.inl h
    · exact Or.inr (order_ld_nonneg hNNx h)
  have hNNg : NN (q.φ R.gVal) := by
    obtain ⟨a, ha⟩ := exists_embR_gVal R
    rw [← ha]
    by_cases h : a = 0
    · left; rw [h, map_zero, map_zero]
    · right; rw [hq a h]
  rw [DPlace.res]
  exact res_eq_zero_of_NN (NN_mul hNNg hNNw)

/-- **Trager's step on class P** (internal, §2.28.22): an elementary integral with rational residues gives `u` with
`ord u = e·M·D(P)` over every place (`D` the residue divisor of P7-S5), and `ord u = 0` where nothing is seen. -/
theorem trager_P {W : Type} [Inhabited W] (F : FactorDeliverable) (S : IrrCertSystem ℚ W)
    [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (hd : inp.den ≠ 0) (hrat : RationalResidues inp) (N : ℕ)
    (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal) :
    ∃ (M : ℕ) (u : L), 1 ≤ M ∧ u ≠ 0 ∧
      (∀ (q : DPlace Ck L) (P : Place inp.C) (e : ℕ), DOver R q P e →
        (q.φ u).order = (e : ℤ) * ((M : ℤ) *
          Risch.GC.K.wdivFun inp.C (resDivP F S inp N).2.1 (resDivP F S inp N).2.2 P)) ∧
      (∀ q : DPlace Ck L, (∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0) → (q.φ u).order = 0) := by
  obtain ⟨-, -, hres⟩ := resDivP_spec F S hC hd hrat N
  obtain ⟨M, u, hM, hu, hord⟩ := trager_of_any Ck L R R.gVal (hrat Ck L R) hel
  have hφpow : ∀ q : DPlace Ck L, (q.φ (u ^ (resDivP F S inp N).1)).order =
      ((resDivP F S inp N).1 : ℤ) * (q.φ u).order := fun q => by
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]
  refine ⟨M, u ^ (resDivP F S inp N).1, hM, pow_ne_zero _ hu, fun q P e he => ?_, fun q hq => ?_⟩
  · have h1 := hres Ck L R q P e he
    rw [hφpow]
    have h3 : ((((resDivP F S inp N).1 : ℤ) * (q.φ u).order : ℤ) : Ck) = (((e : ℤ) * ((M : ℤ) *
        Risch.GC.K.wdivFun inp.C (resDivP F S inp N).2.1 (resDivP F S inp N).2.2 P) : ℤ) : Ck) := by
      push_cast
      rw [hord q]
      linear_combination (M : Ck) * h1
    exact_mod_cast h3
  · have h2 := hord q
    rw [res_unseen_P hC R q hq, mul_zero] at h2
    rw [hφpow, Int.cast_eq_zero.1 h2, mul_zero]

end P

end Risch.AlgC.M4.P7
