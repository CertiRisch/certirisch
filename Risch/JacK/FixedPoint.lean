import Mathlib.RingTheory.PowerSeries.Basic

/-!
# ADR 0027 K2/K3: fixed points of `X`-adic contractions of power series

If `Φ : R⟦X⟧ → R⟦X⟧` improves `X`-adic agreement by one order (`Xⁿ ∣ F − G ⇒ X^{n+1} ∣ Φ F − Φ G`),
it has a fixed point (`exists_fixed`): the coefficientwise limit of `Φⁿ(0)`. This gives the
expansions at Weierstrass discs and at `∞` (`x − r̃ = S(s²)` with `S = w·G(S)`), where Hensel's lemma
does not apply directly (the defining polynomial is not monic).
-/

namespace Risch.JacK

variable {R : Type*} [CommRing R]

open PowerSeries

/-- **Fixed points of `X`-adic contractions.** -/
theorem exists_fixed (Φ : PowerSeries R → PowerSeries R)
    (hΦ : ∀ (n : ℕ) (F G : PowerSeries R), X ^ n ∣ F - G → X ^ (n + 1) ∣ Φ F - Φ G) :
    ∃ Z, Φ Z = Z := by
  set It : ℕ → PowerSeries R := fun n => Φ^[n] 0 with hIt
  -- consecutive iterates agree to order `n`
  have hstep : ∀ n, X ^ n ∣ It (n + 1) - It n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hΦ n _ _ ih
      simpa [hIt, Function.iterate_succ_apply'] using this
  -- iterates agree to order `n` from `n` on
  have hmono : ∀ n k, X ^ n ∣ It (n + k) - It n := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : X ^ n ∣ It (n + k + 1) - It (n + k) :=
        (pow_dvd_pow X (by omega)).trans (hstep (n + k))
      have : It (n + (k + 1)) - It n = (It (n + k + 1) - It (n + k)) + (It (n + k) - It n) := by
        rw [← add_assoc]; ring
      rw [this]; exact dvd_add h1 ih
  set Z := mk fun n => coeff n (It (n + 1)) with hZ
  -- `Z` agrees with `It (n + 1)` to order `n + 1`
  have hZn : ∀ n, X ^ (n + 1) ∣ Z - It (n + 1) := by
    intro n
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hZ, coeff_mk, sub_eq_zero]
    have h := hmono (m + 1) (n - m)
    rw [show m + 1 + (n - m) = n + 1 by omega, X_pow_dvd_iff] at h
    have := h m (by omega)
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  refine ⟨Z, ?_⟩
  ext n
  have h1 := hΦ (n + 1) _ _ (hZn n)
  -- `Φ (It (n + 1)) = It (n + 2)`
  have h2 : Φ (It (n + 1)) = It (n + 2) := by
    simp [hIt, Function.iterate_succ_apply']
  rw [h2, X_pow_dvd_iff] at h1
  have := h1 n (by omega)
  rw [map_sub, sub_eq_zero] at this
  rw [this, hZ, coeff_mk]
  have h3 := hmono (n + 1) 1
  rw [X_pow_dvd_iff] at h3
  have := h3 n (by omega)
  rw [map_sub, sub_eq_zero] at this
  exact this

end Risch.JacK
