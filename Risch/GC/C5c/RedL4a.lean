import Risch.GC.C5c.RedTors

/-!
# ADR 0065 C5c-4, L4 (part a): the truncated tube idempotent

Over any field `F`, for power series `εᵢ(s)` satisfying the table's idempotent equations at `ξ + s`:
* `shiftPS ξ c = c(ξ + s)` is the Taylor expansion (`shiftPS_eq_taylor`);
* `(X − ξ)^d ∣ p ↔ X^d ∣ taylor ξ p` (`dvd_iff_taylor`);
* the polynomials `ε̃ᵢ = taylor (−ξ) (trunc_d εᵢ)` satisfy the idempotent equations modulo `(x − ξ)^d`
  (`epsT_idem`).
-/

set_option linter.unusedSectionVars false

namespace Risch.GC.C5c

open CompPoly Risch Risch.GC Risch.GC.C5 Risch.GC.K Polynomial

local notation "tp" => CPolynomial.toPoly

variable {F : Type} [Field F]

/-- `c(ξ + s)` as a power series over `F`. -/
noncomputable def shiftPS (ξ : F) (c : F[X]) : PowerSeries F :=
  c.eval₂ PowerSeries.C (PowerSeries.C ξ + PowerSeries.X)

lemma shiftPS_eq_taylor (ξ : F) (c : F[X]) : shiftPS ξ c = ((taylor ξ c : F[X]) : PowerSeries F) := by
  have h : (Polynomial.eval₂RingHom PowerSeries.C (PowerSeries.C ξ + PowerSeries.X) : F[X] →+* PowerSeries F) =
      (Polynomial.coeToPowerSeries.ringHom).comp (taylorAlgHom ξ).toRingHom := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom, eval₂_C,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, taylorAlgHom_apply, taylor_C]
      exact (Polynomial.coe_C a).symm
    · simp only [RingHom.coe_comp, Function.comp_apply, Polynomial.coe_eval₂RingHom, eval₂_X,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, taylorAlgHom_apply, taylor_X]
      rw [add_comm]
      change _ = ((X + C ξ : F[X]) : PowerSeries F)
      rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
  exact congrArg (fun f => f c) h

lemma dvd_iff_taylor (ξ : F) (d : ℕ) (p : F[X]) : (X - C ξ) ^ d ∣ p ↔ X ^ d ∣ taylor ξ p := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨taylor ξ r, ?_⟩
    rw [← taylorAlgHom_apply, map_mul, map_pow, taylorAlgHom_apply, taylorAlgHom_apply, map_sub, taylor_X, taylor_C,
      add_sub_cancel_right]
  · rintro ⟨r, hr⟩
    refine ⟨taylor (-ξ) r, ?_⟩
    have h1 : p = taylor (-ξ) (taylor ξ p) := by rw [taylor_taylor, neg_add_cancel, taylor_zero]
    rw [h1, hr, ← taylorAlgHom_apply, map_mul, map_pow, taylorAlgHom_apply, taylorAlgHom_apply, taylor_X,
      map_neg, sub_eq_add_neg]

/-- `ε̃ᵢ(x) = trunc_d(εᵢ)(x − ξ)`. -/
noncomputable def epsT (ξ : F) (d : ℕ) {n : ℕ} (ε : Fin n → PowerSeries F) (i : Fin n) : F[X] :=
  taylor (-ξ) (PowerSeries.trunc d (ε i))

lemma taylor_epsT (ξ : F) (d : ℕ) {n : ℕ} (ε : Fin n → PowerSeries F) (i : Fin n) :
    taylor ξ (epsT ξ d ε i) = PowerSeries.trunc d (ε i) := by
  rw [epsT, taylor_taylor, add_neg_cancel, taylor_zero]

lemma trunc_trunc3 (d : ℕ) (a b c : PowerSeries F) :
    PowerSeries.trunc d ((PowerSeries.trunc d a : PowerSeries F) * (PowerSeries.trunc d b : PowerSeries F) * c) =
      PowerSeries.trunc d (a * b * c) := by
  rw [mul_assoc, PowerSeries.trunc_trunc_mul, mul_comm a, mul_assoc, PowerSeries.trunc_trunc_mul]
  ring_nf

lemma trunc_coe_trunc (d : ℕ) (a : PowerSeries F) :
    PowerSeries.trunc d (PowerSeries.trunc d a : PowerSeries F) = PowerSeries.trunc d a := by
  have := PowerSeries.trunc_trunc_mul (n := d) a 1
  simpa using this

/-- **The truncated tube is idempotent mod `(x − ξ)^d`.** -/
lemma epsT_idem (ξ : F) (d : ℕ) {n : ℕ} (m : Fin n → Fin n → Fin n → F[X]) (ε : Fin n → PowerSeries F)
    (hid : ∀ k, ∑ i, ∑ j, ε i * ε j * shiftPS ξ (m i j k) = ε k) (k : Fin n) :
    (X - C ξ) ^ d ∣ (∑ i, ∑ j, epsT ξ d ε i * epsT ξ d ε j * m i j k) - epsT ξ d ε k := by
  rw [dvd_iff_taylor, Polynomial.X_pow_dvd_iff]
  intro t ht
  have hT : ((taylor ξ ((∑ i, ∑ j, epsT ξ d ε i * epsT ξ d ε j * m i j k) - epsT ξ d ε k) : F[X]) :
      PowerSeries F) = (∑ i, ∑ j, (PowerSeries.trunc d (ε i) : PowerSeries F) * (PowerSeries.trunc d (ε j) :
        PowerSeries F) * ((taylor ξ (m i j k) : F[X]) : PowerSeries F)) - (PowerSeries.trunc d (ε k) : PowerSeries F) := by
    rw [← taylorAlgHom_apply, map_sub, map_sum]
    simp only [map_sum, map_mul, taylorAlgHom_apply, taylor_epsT, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.eval₂_finset_sum]
    rw [Polynomial.coeToPowerSeries.ringHom_apply.symm.trans rfl]
    simp only [map_sum, map_mul]
    rfl
  have htr : PowerSeries.trunc d ((taylor ξ ((∑ i, ∑ j, epsT ξ d ε i * epsT ξ d ε j * m i j k) - epsT ξ d ε k) :
      F[X]) : PowerSeries F) = 0 := by
    rw [hT, map_sub, map_sum, trunc_coe_trunc]
    simp only [map_sum, trunc_trunc3, ← shiftPS_eq_taylor]
    have : ∑ x, ∑ x_1, PowerSeries.trunc d (ε x * ε x_1 * shiftPS ξ (m x x_1 k)) =
        PowerSeries.trunc d (∑ i, ∑ j, ε i * ε j * shiftPS ξ (m i j k)) := by simp only [map_sum]
    rw [this, hid k, sub_self]
  have := congrArg (fun p : F[X] => p.coeff t) htr
  simp only [PowerSeries.coeff_trunc, if_pos ht, Polynomial.coeff_coe, Polynomial.coeff_zero] at this
  exact this

end Risch.GC.C5c
