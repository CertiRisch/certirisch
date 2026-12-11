import Risch.AlgC.M4.P8.DescKP
import Risch.AlgC.M4.P8.ResDivPKSpec
import Risch.AlgC.M4.P7.TragerP
import Risch.AlgC.M2.RB.TragerSpan
import Risch.AlgC.M2.RB.TorsionK

/-!
# ADR 0062 P8 (§2.29.2 step 6): Trager's span step and the torsion of each coordinate divisor

`trager_span_any`: M2-S9 (`trager_span`) for any `r` with an elementary integral: for every ℚ-linear `λ : Ck → ℚ`,
some `u` has `ord_p u = m·λ(res_p r)` at every `DPlace`. `torsion_of_elementary_PK`: milestone 3's
`torsion_of_elementary3` on class P: at `λ = coord_k ∘ τ⁻¹ ∘ π_ρ` (`lamK`), P8-S1 (`resDivPK_spec`) turns this into
`ord u^M = e·m'·D_k(Q)` over every `Kᵢ`-place, residues vanish at unseen places (`res_unseen_P`), and the descent over
`Kᵢ` (`principal_descent_PK`) makes `m'·D_k` principal.
-/

set_option linter.unusedSectionVars false

namespace Risch.AlgC.M4.P8

open Polynomial CompPoly Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Risch.AlgC Risch.AlgC.M1 Risch.AlgC.M2
  Risch.AlgC.M3 Risch.AlgC.M4 Risch.AlgC.M4.P7 Risch.AlgC.M4.P4 Risch.NumField Laurent
open scoped Differential Risch

local notation "tp" => CompPoly.CPolynomial.toPoly

set_option linter.unusedVariables false in
/-- **Trager's span step for any `r`** (M2-S9's proof; no hypothesis on the curve). -/
theorem trager_span_any {inp : AlgInput} {Ck : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
    (L : Type) [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (r : L)
    (hel : HasElementaryIntegralAnyConstants L r) (lam : Ck →ₗ[ℚ] ℚ) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L, ((p.φ u).order : ℚ) = (m : ℚ) * lam (p.res r) := by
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
  have hres : ∀ q : DPlace Ck L, q.res r = ∑ i, γ i * (((q.φ (u' i)).order : ℤ) : Ck) := fun q => by
    rw [hfF, DPlace.res_add, DPlace.res_deriv, add_zero, DPlace.res_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [DPlace.res_const_mul]
    congr 1
    show q.res ((u' i)′ / u' i) = _
    rw [q.res_logDeriv (hu' i)]
  have hlint : ∀ n : ℤ, ∀ z : Ck, lam (z * (n : Ck)) = n * lam z := fun n z => by
    rw [show (z * (n : Ck)) = (n : ℚ) • z by rw [Rat.smul_def]; push_cast; ring, map_smul, smul_eq_mul]
  obtain ⟨D, hD, hn⟩ := exists_common_den Finset.univ fun i => lam (γ i)
  choose nn hnn using fun i => hn i (Finset.mem_univ i)
  refine ⟨D, ∏ i, u' i ^ nn i, hD, Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hu' i), fun p => ?_⟩
  have hord : (p.φ (∏ i, u' i ^ nn i)).order = ∑ i, nn i * (p.φ (u' i)).order := by
    rw [map_prod, order_prod' _ _ fun i _ => by rw [map_zpow₀]; exact zpow_ne_zero _ ((_root_.map_ne_zero _).2 (hu' i))]
    apply Finset.sum_congr rfl; intro i _
    rw [map_zpow₀, order_zpow' ((_root_.map_ne_zero _).2 (hu' i))]
  rw [hord, hres p, map_sum]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [hlint, mul_comm ((D : ℕ) : ℚ), mul_assoc, ← hnn i, mul_comm]


section Alg

variable {inp : AlgInput} [Fact (Irreducible inp.C.toPolyK)] {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck]
  [Field L] [Differential L] [Algebra Ck L] [CharZero L]

lemma interpMonic_monic (D : ℕ) (val : ℚ → ℚ) : (tp (interpMonic D val)).Monic := by
  have hinj : Set.InjOn (fun i : ℕ => (i : ℚ)) (Finset.range D) := fun a _ b _ h => Nat.cast_injective h
  have hI : tp (interpMonic D val) = X ^ D + Lagrange.interpolate (Finset.range D) (fun i : ℕ => (i : ℚ))
      (fun i => val (i : ℚ) - (i : ℚ) ^ D) := by
    rw [interpMonic, CPolynomial.toPoly_add, CPolynomial.toPoly_pow, pX, CPolynomial.X_toPoly,
      CompPoly.CPolynomial.CLagrange.cinterpolate_eq_interpolate]
  have hIdeg := Lagrange.degree_interpolate_lt (s := Finset.range D) (v := fun i : ℕ => (i : ℚ))
    (fun i => val (i : ℚ) - (i : ℚ) ^ D) hinj
  rw [Finset.card_range] at hIdeg
  rw [hI]; exact Polynomial.monic_X_pow_add hIdeg

lemma isAlgebraic_of_cval {z : Ck} {c : PQ} (hc : (tp c).Monic) (h : cval z c = 0) : IsAlgebraic ℚ z :=
  ⟨tp c, hc.ne_zero, by rw [aeval_def]; exact h⟩

lemma resFinP_monic (inp : AlgInput) : (tp (resFinP inp)).Monic := by
  unfold resFinP; dsimp only; exact interpMonic_monic _ _

lemma resInfP_monic (inp : AlgInput) : (tp (resInfP inp)).Monic := by
  unfold resInfP; exact interpMonic_monic _ _

/-- **Residues of `g` are algebraic** on class P (roots of `resFinP`, `resInfP`, times integers). -/
lemma res_isAlgebraic_P (hC : ClassP inp.C) (hd : inp.den ≠ 0) (R : AlgReal inp Ck L) (p : DPlace Ck L) :
    IsAlgebraic ℚ (p.res R.gVal) := by
  have hint : ∀ m : ℤ, IsAlgebraic ℚ ((m : ℤ) : Ck) := fun m => by
    rw [show ((m : ℤ) : Ck) = algebraMap ℚ Ck (m : ℚ) by simp]; exact isAlgebraic_algebraMap _
  obtain ⟨hfin, hinf⟩ := res_root_P hC hd R p
  rcases DPlace.cases R p with ⟨hx, -⟩ | ⟨e, he, hxe⟩
  · obtain ⟨m, -, -, h⟩ := hfin hx
    rcases h with h0 | ⟨-, hres, hc⟩
    · rw [h0]; exact isAlgebraic_zero
    · rw [hres]; exact (hint m).mul (isAlgebraic_of_cval (resFinP_monic inp) hc)
  · obtain ⟨β, -, hres, hc⟩ := hinf e he hxe
    rw [hres]
    exact (hint e).mul (isAlgebraic_of_cval (resInfP_monic inp) hc)

end Alg

/-- **The torsion of each coordinate divisor** (milestone 3's `torsion_of_elementary3` on class P): if `g` has an
elementary integral, `N·D_k` is principal over `Kᵢ` for some `N ≥ 1`. -/
theorem torsion_of_elementary_PK (F : FactorDeliverable) {W₀ : Type} [Inhabited W₀] (S₀ : IrrCertSystem ℚ W₀)
    (inp : AlgInput) [Fact (Irreducible inp.C.toPolyK)] (hC : ClassP inp.C) (hd : inp.den ≠ 0) (N i : ℕ)
    [Fact (Irreducible (resFieldP inp i).poly)] [Fact (Irreducible (inp.C.baseChange (NF (resFieldP inp i))).toPolyK)]
    {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
    [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L) (hel : HasElementaryIntegralAnyConstants L R.gVal)
    (k : ℕ) (hk : k < ((resFactorsP inp).getD i 0).natDegree)
    (D : Risch.GC.K.Divisor (inp.C.baseChange (NF (resFieldP inp i))))
    (hD : ⇑D = Risch.GC.K.wdivFun (inp.C.baseChange (NF (resFieldP inp i)))
      (resDivPK F S₀ inp i N).2.1 ((resDivPK F S₀ inp i N).2.2.getD k default)) :
    ∃ N' : ℕ, 1 ≤ N' ∧ ∃ a, Risch.GC.K.PrincipalRel (inp.C.baseChange (NF (resFieldP inp i))) (N' • D) 0 a := by
  classical
  -- `τ`: the generator to a root `ρ` of `Rᵢ`'s modulus
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Ck, aeval ρ (resFieldP inp i).poly = 0 := by
    have hirr : Irreducible (resFieldP inp i).poly := Fact.out
    have hdeg : ((resFieldP inp i).poly.map (algebraMap ℚ Ck)).degree ≠ 0 := by
      rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨ρ, by rw [aeval_def, ← Polynomial.eval_map]; exact hρ⟩
  set τ := embAt (resFieldP inp i) ρ hρ with hτ
  have hτg : τ NF.gen = ρ := embAt_gen _ ρ hρ
  -- M2-S9 at `λ = coord_k ∘ τ⁻¹ ∘ π_ρ`
  obtain ⟨m', u, hm', hu, hordu⟩ := trager_span_any L R R.gVal hel (lamK (resFieldP inp i) ρ hρ k)
  -- M2-S19K
  obtain ⟨-, -, -, -, -, -, -, hk19⟩ := resDivPK_spec F S₀ inp hC hd N i
  have hres := (hk19 k hk).2 Ck L R τ
  set M := (resDivPK F S₀ inp i N).1
  have hφpow : ∀ q : DPlace Ck L, (q.φ (u ^ M)).order = (M : ℤ) * (q.φ u).order := fun q => by
    rw [map_pow, HahnSeries.order_pow, nsmul_eq_mul]
  have hord' : ∀ (q : DPlace Ck L) (Q : Risch.GC.K.Place (inp.C.baseChange (NF (resFieldP inp i)))) (e : ℕ),
      DOverK (NF (resFieldP inp i)) R τ q Q e → (q.φ (u ^ M)).order = (e : ℤ) * (m' • D) Q := by
    intro q Q e hqQ
    obtain ⟨a, ha, hma⟩ := hres q Q e hqQ
    rw [hτg] at ha
    have hlam := lamK_spec (resFieldP inp i) ρ hρ k _ (res_isAlgebraic_P hC hd R q) a ha
    have h2 := hordu q
    rw [hlam] at h2
    rw [hφpow, Finsupp.smul_apply, nsmul_eq_mul]
    have hma' : (M : ℚ) * crdK (resFieldP inp i) a k = (e : ℚ) * (D Q : ℚ) := by
      rw [congrFun hD Q]; exact hma
    have h3 : (((M : ℤ) * (q.φ u).order : ℤ) : ℚ) = (((e : ℤ) * ((m' : ℤ) * D Q) : ℤ) : ℚ) := by
      push_cast
      rw [h2]
      linear_combination (m' : ℚ) * hma'
    exact_mod_cast h3
  have hunseen' : ∀ q : DPlace Ck L, (∀ a : FF (inp.C.baseChange (NF (resFieldP inp i))), a ≠ 0 →
      (q.φ (embRK (NF (resFieldP inp i)) R τ a)).order = 0) → (q.φ (u ^ M)).order = 0 := by
    intro q hq
    have hq0 : ∀ a : FF inp.C, a ≠ 0 → (q.φ (embR R a)).order = 0 := fun a ha => by
      rw [← embRK_bcMap (NF (resFieldP inp i)) R τ a]
      exact hq _ ((_root_.map_ne_zero _).2 ha)
    have h2 := hordu q
    rw [res_unseen_P hC R q hq0, map_zero, mul_zero] at h2
    rw [hφpow, Int.cast_eq_zero.1 h2, mul_zero]
  obtain ⟨a, ha⟩ := principal_descent_PK hC (NF (resFieldP inp i)) Ck L R τ (m' • D) (u ^ M)
    (pow_ne_zero _ hu) hord' hunseen'
  exact ⟨m', hm', a, ha⟩
end Risch.AlgC.M4.P8
