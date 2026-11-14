import Risch.JacK.Pkg
import Risch.JacK.WDiscZero
import Risch.JacK.Triangular

/-!
# ADR 0027 K5 (T8): the Weierstrass disc package

At a root `r` of `f` (`x = r + s²U₀(s²)`, `y = s`): the numerator `A(x(s)) + sB(x(s))` is nonzero mod
`p` (`map_red_GW_ne_zero`: otherwise `Q̄(x̄(s)) = 0` with `x̄ − r̄ = s²·unit`, so `Q̄ = 0`, excluded
by parity), and `wdisc_pkg` gives its zero polynomial `W^N` with roots the `y`-values in the disc.
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic (sh)

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "E2" => PowerSeries.expand (R := ℤ_[p]) 2 two_ne_zero

lemma aeval_C_add {R : Type*} [CommRing R] (r : R) (y : PowerSeries R) (Q : R[X]) :
    aeval (PowerSeries.C r + y) Q = aeval y (Q.comp (X + C r)) := by
  rw [aeval_comp, map_add, aeval_X, aeval_C, add_comm]; rfl

lemma aeval_X_mul_ne_zero {k : Type*} [Field k] {U : PowerSeries k}
    (hU : PowerSeries.constantCoeff U ≠ 0) {q : k[X]} (hq : q ≠ 0) :
    aeval (PowerSeries.X * U) q ≠ 0 := by
  intro h0
  have hl := (coeff_aeval_mul_lowest (U := U) (u := 1) (q := q) (i₀ := q.natTrailingDegree)
    (fun i hi => coeff_eq_zero_of_lt_natTrailingDegree hi)).2
  rw [h0, zero_mul, map_zero, map_one, mul_one] at hl
  have hlc : q.coeff q.natTrailingDegree ≠ 0 := by
    rw [← trailingCoeff]; exact mt trailingCoeff_eq_zero.1 hq
  exact (mul_ne_zero hlc (pow_ne_zero _ hU)) hl.symm

lemma expand_injective {R : Type*} [CommRing R] : Function.Injective (PowerSeries.expand (R := R) 2 two_ne_zero) := by
  intro a b h; ext n
  have := congrArg (PowerSeries.coeff (2 * n)) h
  simpa [PowerSeries.coeff_expand] using this

/-- **The reduced norm is nonzero** (primitive `A, B`, `f̄` of odd degree; parity). -/
lemma norm_red_ne_zero {f A B : ℤ_[p][X]} (hf : Odd (f.map red).natDegree)
    (hAB : A.map red ≠ 0 ∨ B.map red ≠ 0) : (A ^ 2 - B ^ 2 * f).map red ≠ 0 := by
  intro hz
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_mul] at hz
  have hB : B.map red = 0 := Risch.Jac.Padic.parity hf (by rw [hz, natDegree_zero])
  have hA : A.map red = 0 := by rw [hB] at hz; simpa using hz
  rcases hAB with h | h
  · exact h hA
  · exact h hB

/-- **A Weierstrass disc's numerator is nonzero mod `p`.** -/
lemma map_red_GW_ne_zero {f A B : ℤ_[p][X]} (hQ : (A ^ 2 - B ^ 2 * f).map red ≠ 0)
    {r : ℤ_[p]} {U0 : PowerSeries ℤ_[p]}
    (hU0 : aeval (PowerSeries.C r + PowerSeries.X * U0) f = PowerSeries.X)
    (hU0c : IsUnit (PowerSeries.constantCoeff U0)) :
    PowerSeries.map red (aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) A +
      PowerSeries.X * aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) B) ≠ 0 := by
  intro h0
  set xs := E2 (PowerSeries.C r + PowerSeries.X * U0)
  have hxf : aeval xs f = PowerSeries.X ^ 2 := by
    rw [show xs = E2 (PowerSeries.C r + PowerSeries.X * U0) from rfl, Polynomial.aeval_algHom_apply,
      hU0, PowerSeries.expand_X]
  have e : (aeval xs A + PowerSeries.X * aeval xs B) * (aeval xs A - PowerSeries.X * aeval xs B) =
      aeval xs (A ^ 2 - B ^ 2 * f) := by
    rw [map_sub, map_mul, map_pow, map_pow, hxf]; ring
  have h1 := congrArg (fun F => F * PowerSeries.map red (aeval xs A - PowerSeries.X * aeval xs B)) h0
  simp only [zero_mul] at h1
  rw [← map_mul, e, map_aeval_ps] at h1
  set Q := (A ^ 2 - B ^ 2 * f).map red
  rw [show xs = E2 (PowerSeries.C r + PowerSeries.X * U0) from rfl, PowerSeries.map_expand,
    Polynomial.aeval_algHom_apply, map_add, map_mul, PowerSeries.map_C, PowerSeries.map_X] at h1
  have h2 : aeval (PowerSeries.C (red r) + PowerSeries.X * PowerSeries.map red U0) Q = 0 :=
    expand_injective (h1.trans (map_zero _).symm)
  rw [aeval_C_add] at h2
  have hU : PowerSeries.constantCoeff (PowerSeries.map red U0) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    intro h0; have := hU0c.map red; rw [h0] at this; exact not_isUnit_zero this
  refine aeval_X_mul_ne_zero hU ?_ h2
  intro hc
  apply hQ
  have := congrArg (fun P => P.comp (X - C (red r))) hc
  simpa [comp_assoc] using this

/-- **The Weierstrass disc package**: `A(x(s)) + sB(x(s)) = W^N h` with `W`'s roots the `y`-values of
the roots of `U` in the disc of `r`. -/
theorem wdisc_pkg {f A B : ℤ_[p][X]} (hQ : (A ^ 2 - B ^ 2 * f).map red ≠ 0) {r : ℤ_[p]} (hr : f.eval r = 0)
    (hu : IsUnit (f.derivative.eval r)) {U0 : PowerSeries ℤ_[p]}
    (hU0 : aeval (PowerSeries.C r + PowerSeries.X * U0) f = PowerSeries.X)
    (hU0c : IsUnit (PowerSeries.constantCoeff U0))
    {U V : 𝕂[X]} (hU : U.Monic) {κ : 𝕂} (hκ : κ ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    (hF1 : (A ^ 2 - B ^ 2 * f).map ψ = C κ * U ^ N)
    (hF2 : ∀ α ∈ U.roots, (A.map ψ).eval α + (B.map ψ).eval α * V.eval α = 0)
    (hF3 : ∀ α ∈ U.roots, V.eval α ≠ 0 → ¬((A.map ψ).eval α = 0 ∧ (B.map ψ).eval α = 0))
    (hF4 : ∀ α ∈ U.roots, V.eval α ^ 2 = (f.map ψ).eval α) :
    ∃ (W : ℤ_[p][X]) (h : PowerSeries ℤ_[p]),
      W.IsDistinguishedAt (IsLocalRing.maximalIdeal ℤ_[p]) ∧ IsUnit h ∧
      aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) A +
        PowerSeries.X * aeval (E2 (PowerSeries.C r + PowerSeries.X * U0)) B =
          ((W ^ N : ℤ_[p][X]) : PowerSeries ℤ_[p]) * h ∧
      (W.map ψ).roots = (U.roots.filter fun α => ‖α - ψ r‖ < 1).map V.eval := by
  obtain ⟨Z, h, hZ, hh, hG⟩ := exists_wfact (map_red_GW_ne_zero hQ hU0 hU0c)
  have hG' := hG
  rw [map_add, PowerSeries.expand_C] at hG'
  have r1 := wdisc_roots hr hu hU0 hU hκ hF1 hF2 hF3 hF4 hZ hh hG'
  obtain ⟨W, hW, hZW, hWr⟩ := exists_root_poly hZ hN r1
  exact ⟨W, h, hW, hh, by rw [← hZW]; exact hG, hWr⟩

end Risch.JacK
