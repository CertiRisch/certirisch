import Risch.AlgC.M1.ResUpper
import Risch.Monomial.AnyConstants
import Risch.Hyp.Liouville

/-!
# ADR 0054 stage M1e: M1-S9 `trager_super` (amendment C: with `num.length ≤ n`)

Trager's step on G5's curves with rational residues (generalizing `trager_core`). If the
`y^{≥1}` part `r = g − g₀` has an elementary integral (new constants allowed), then some multiple
of its residue divisor is principal: there are `m ≥ 1` and `u ≠ 0` with `ord_p u = m·res_p r` at
every place.

- **The residues of `r` are rational** (`res_upper_rat`). With `num.length ≤ n` and rational
  residues of `g`, `roots_of_res_rat` (M1-S13's converse) makes `G(α, β)/D′(α)` rational. At a finite
  place `res r = e·G(α, β)/D′(α)`, and at `∞` it is `0`.
- **Liouville** (`liouville_anyConstants`, the constants of `L` being `Ck`, algebraically closed)
  gives `r = Σ γᵢ uᵢ′/uᵢ + v′`, so `res_p r = Σ γᵢ ord_p uᵢ`.
- **A `ℚ`-linear `λ : Ck → ℚ` with `λ 1 = 1`** turns this into `res_p r = Σ λ(γᵢ) ord_p uᵢ`. With
  a common denominator `m` of the `λ(γᵢ)`, `u = Π uᵢ^{m·λ(γᵢ)}` has `ord_p u = m·res_p r`.
-/

namespace Risch.AlgC.M1

open Risch Risch.Hyp Risch.GC Risch.GCInt Risch.G5 Polynomial Laurent CompPoly
open scoped Differential Risch

local notation "tp" => CPolynomial.toPoly

section
variable {Ck L : Type} [Field Ck] [IsAlgClosed Ck] [CharZero Ck] [Field L] [Differential L]
  [Algebra Ck L] [CharZero L]

/-- **The residues of the `y^{≥1}` part are rational** (`num.length ≤ n`, rational residues of `g`). -/
lemma res_upper_rat {inp : AlgInput} (hS : superM1 inp.C = true) (hd : inp.den ≠ 0)
    (hlen : inp.num.length ≤ inp.C.n) (R : AlgReal inp Ck L)
    (hres : ∀ p : DPlace Ck L, p.res R.gVal ∈ Set.range (algebraMap ℚ Ck)) (p : DPlace Ck L) :
    p.res (R.gVal - g0Val R) ∈ Set.range (algebraMap ℚ Ck) := by
  classical
  haveI : Fact (Irreducible inp.C.toPolyK) := ⟨irreducible_of_checkEis' _ _ (checkEis_eisOf _ hS)⟩
  obtain ⟨T, hT, hn2, -⟩ := infData_facts hS
  obtain ⟨-, hU⟩ := roots_of_res_rat hS hd hlen hT R hres
  have hh := checkHerm_hermOf inp.C hS (gOf inp) hd
  obtain ⟨-, hcop⟩ := herm_sound hh
  have hDrs : (Polynomial.map (algebraMap ℚ Ck) (tp (hermOf inp.C (gOf inp)).r.d)).Separable :=
    Polynomial.Separable.map (show (tp (hermOf inp.C (gOf inp)).r.d).Separable from hcop)
  obtain ⟨hup, hr0⟩ := up_decomp hS hd hlen R
  rw [← mem_Q_iff, hup, DPlace.res_add, DPlace.res_deriv, zero_add]
  rcases DPlace.cases R p with ⟨hx, e, he, hse⟩ | ⟨e, he, hx⟩
  · obtain ⟨-, hYn⟩ := DPlace.y_reg hS R p hT hx
    rw [DPlace.res_fin hS R p hT hx he hse _ _ hDrs]
    split_ifs with hroot
    · have hmem : (p.φ R.y).coeff 0 ∈ ((X ^ inp.C.n - Polynomial.C ((tCk (Ck := Ck) T).eval
          ((p.φ R.x).coeff 0)) : Ck[X]).roots) := by
        rw [mem_roots (X_pow_sub_C_ne_zero (by omega) _)]
        simp [hYn]
      have h := (mem_Q_iff _).2 (hU _ ((mem_roots hDrs.ne_zero).2 hroot) _ hmem)
      have heQ : (e : Ck) ∈ RingHom.fieldRange (algebraMap ℚ Ck) := by
        rw [show (e : Ck) = algebraMap ℚ Ck (e : ℚ) by simp]; exact ⟨_, rfl⟩
      rw [mul_div_assoc]
      exact mul_mem heQ h
    · exact zero_mem _
  · rw [Finset.sum_div, DPlace.res_sum, Finset.sum_eq_zero]
    · exact zero_mem _
    intro k hk
    rw [mul_div_right_comm, ← map_div₀]
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [pow_zero, mul_one, hr0, ← neg_one_mul, show (-1 : L) = algebraMap Ck L (-1) by simp,
        DPlace.res_const_mul, DPlace.res_deriv, mul_zero]
    · exact res_inf_y hS R p he hx hk1 (Finset.mem_range.1 hk) _

end

/-- **M1-S9 (Trager's step on G5's curves, rational residues; generalizes `trager_core`; amendment
C),** on the `y^{≥1}` part (M1-S21): if it has an elementary integral, a multiple of its residue
divisor is principal. -/
theorem trager_super_of {inp : AlgInput}
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hr : ∀ p : DPlace Ck L, p.res (R.gVal - g0Val R) ∈ Set.range (algebraMap ℚ Ck))
    (hel : Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : Ck) = (m : Ck) * p.res (R.gVal - g0Val R) := by
  classical
  set r := R.gVal - g0Val R with hrdef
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

/-- **M1-S9 (Trager's step on G5's curves, rational residues; generalizes `trager_core`; amendment
C),** on the `y^{≥1}` part (M1-S21): if it has an elementary integral, a multiple of its residue
divisor is principal. (The proof is `trager_super_of`'s from the upper part's rational residues, ADR 0060 S6a.) -/
theorem trager_super {inp : AlgInput} (hS : S1 inp) (hlen : inp.num.length ≤ inp.C.n)
    (Ck L : Type) [Field Ck] [IsAlgClosed Ck]
    [CharZero Ck] [Field L] [Differential L] [Algebra Ck L] [CharZero L] (R : AlgReal inp Ck L)
    (hel : Risch.HasElementaryIntegralAnyConstants L (R.gVal - g0Val R)) :
    ∃ (m : ℕ) (u : L), 1 ≤ m ∧ u ≠ 0 ∧ ∀ p : DPlace Ck L,
      ((p.φ u).order : Ck) = (m : Ck) * p.res (R.gVal - g0Val R) := by
  obtain ⟨hsup, hd, hrat⟩ := hS
  exact trager_super_of Ck L R (res_upper_rat hsup hd hlen R (hrat Ck L R)) hel

end Risch.AlgC.M1
