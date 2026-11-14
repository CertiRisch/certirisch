import Risch.JacK.ResChange
import Risch.JacK.FixedPoint
import Risch.Jac.Disc.ResidueMulti
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# ADR 0027 K3: the local residue at a Weierstrass disc

At a Weierstrass centre `r` (`s = y`, `x(s) = r + S(s²)`, `S(w) = w·U₀(w)`), the disc's residue
`res_{s^{2ej}}(ω·φ^j)` (`ω = 2H(x)S′(s²) ds`, `φ = (a + s·b)(x)/(s^{2e}·unit)`) equals the `x`-line
residue at `r` of `2H·Q_j/Den^j` (`(a + by)^j = P_j + Q_j·y`, `Den = (x − r)^e·Wo`), i.e.
`resP((X − r)^{ej}, rr)` for the partial-fraction numerator `rr` (`wdisc_local_res`). The even part
`2H·P_j·(…)(s²)` has no odd coefficient; the odd part `s·O(s²)` gives `coeff_{ej−1} O`, which
`res_change` identifies with the `x`-line coefficient.
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic

/-- The `y`-split of `(a + b·y)^j` (`tr`) in any commutative ring with `y₀² = f(x₀)`. -/
lemma pow_branch_gen {S : Type*} [CommRing S] {R : Type*} [CommRing R] [Algebra R S]
    (a b f : R[X]) (x₀ y₀ : S) (hy : y₀ ^ 2 = aeval x₀ f) (j : ℕ) :
    (aeval x₀ a + aeval x₀ b * y₀) ^ j = aeval x₀ (tr a b f j).1 + aeval x₀ (tr a b f j).2 * y₀ := by
  induction j with
  | zero => simp [tr]
  | succ j ih =>
    rw [pow_succ, ih]
    simp only [tr, map_add, map_mul]
    linear_combination (aeval x₀ (tr a b f j).2 * aeval x₀ b) * hy

variable {p : ℕ} [hp : Fact p.Prime]

lemma cf_X_pow (m n : ℕ) (hm : 1 ≤ m) :
    cf ((X : ℤ_[p][X]) ^ m) n = if n = m - 1 then 1 else 0 := by
  rw [cf, resP_def, natDegree_X_pow]
  split_ifs with h
  · subst h
    rw [(modByMonic_eq_self_iff (monic_X_pow m)).2 (by
      rw [degree_X_pow, degree_X_pow]; exact_mod_cast Nat.sub_lt hm one_pos), coeff_X_pow,
      if_pos rfl]; simp
  · rcases lt_or_ge n m with hlt | hge
    · rw [(modByMonic_eq_self_iff (monic_X_pow m)).2 (by
        rw [degree_X_pow, degree_X_pow]; exact_mod_cast hlt), coeff_X_pow, if_neg (Ne.symm h)]
      simp
    · have : (X : ℤ_[p][X]) ^ m ∣ X ^ n := pow_dvd_pow X hge
      rw [(modByMonic_eq_zero_iff_dvd (monic_X_pow m)).2 this, coeff_zero]; simp

/-- `res` at `Xᵐ` reads the coefficient `m − 1`. -/
lemma res_X_pow (m : ℕ) (hm : 1 ≤ m) (A : PowerSeries ℚ_[p]) :
    res ((X : ℤ_[p][X]) ^ m) A = PowerSeries.coeff (m - 1) A := by
  rw [res]
  simp_rw [cf_X_pow m _ hm, mul_ite, mul_one, mul_zero]
  exact tsum_ite_eq (m - 1) _

/-- `resP` at `(X − r)ᵐ` reads the coefficient `m − 1` of the shift. -/
lemma resP_X_sub_C_pow {R : Type*} [CommRing R] [IsDomain R] (r : R) (m : ℕ) (hm : 1 ≤ m)
    (N : R[X]) : resP ((X - C r) ^ m) N = (N.comp (X + C r)).coeff (m - 1) := by
  rw [← resP_comp_X_add_C ((monic_X_sub_C r).pow m) N r, pow_comp, sub_comp, X_comp, C_comp,
    add_sub_cancel_right, resP_def, natDegree_X_pow]
  set M := N.comp (X + C r)
  have h := modByMonic_add_div M (X ^ m)
  have := congrArg (coeff · (m - 1)) h
  simp only [coeff_add, coeff_X_pow_mul', if_neg (by omega : ¬ m ≤ m - 1), add_zero] at this
  exact this

end Risch.JacK
