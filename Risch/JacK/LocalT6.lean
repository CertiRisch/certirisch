import Risch.JacK.T6Assembly
import Risch.JacK.Columns
import Risch.JacK.Phase1C
import Risch.JacK.Step8
import Risch.JacK.PkgW

/-!
# ADR 0027 K5 (T8): the per-disc T6 data

Support of `Δ` (pair discs: columns `1..k`, `hsupp_pair`; Weierstrass discs and `∞`: the odd columns,
`hsupp_odd`), `Δ ≡ 0 (mod p)` (`bdd_rev_sub`), summability (`summable_c_ell`), the column coefficients
in standard form (`col_pair`, `col_wdisc`, `col_inf`) and `eq_of_revPS_eq` for Step 8.
-/

open Polynomial

namespace Risch.JacK

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)
local notation "PSQ" => PowerSeries ℚ_[p]

open Risch.Jac.Padic (sh toQ)

lemma eq_of_revPS_eq {W V : ℤ_[p][X]} (hd : W.natDegree = V.natDegree)
    (h : revPS W = revPS V) : W = V := by
  refine Polynomial.ext fun i => ?_
  have key : ∀ n, W.reverse.coeff n = V.reverse.coeff n := fun n => by
    have := congrArg (PowerSeries.coeff n) h
    rw [revPS, revPS, Risch.Jac.Padic.coeff_ps, Risch.Jac.Padic.coeff_ps] at this
    exact Subtype.ext this
  by_cases hi : i ≤ W.natDegree
  · have h1 := key (W.natDegree - i)
    rw [coeff_reverse, coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hi, hd,
      revAt_le (by omega), Nat.sub_sub_self (hd ▸ hi)] at h1
    exact h1
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

lemma coeff_revPS_eq_zero {W : ℤ_[p][X]} {n : ℕ} (hn : W.natDegree < n) :
    PowerSeries.coeff n (revPS W) = 0 := by
  rw [revPS, Risch.Jac.Padic.coeff_ps, coeff_reverse, revAt_eq_self_of_lt hn,
    coeff_eq_zero_of_natDegree_lt hn]; simp

/-- Support of a pair disc's `Δ`: the columns `1, …, k`. -/
lemma hsupp_pair {W V : ℤ_[p][X]} (hW : W.Monic) (hV : V.Monic) {k : ℕ} (hWk : W.natDegree = k)
    (hVk : V.natDegree = k) {n : ℕ} (hn : n ∉ (Finset.range k).image (· + 1)) :
    PowerSeries.coeff n (revPS W - revPS V) = 0 := by
  rw [map_sub]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_revPS hW, constantCoeff_revPS hV, sub_self]
  · have hk : k < n := by
      by_contra h
      exact hn (Finset.mem_image.2 ⟨n - 1, Finset.mem_range.2 (by omega), by omega⟩)
    rw [coeff_revPS_eq_zero (by omega), coeff_revPS_eq_zero (by omega), sub_self]

/-- Support of a Weierstrass disc's `Δ`: the odd columns `1, 3, …, 2d′ − 1`. -/
lemma hsupp_odd {W : ℤ_[p][X]} {d' : ℕ} (hWd : W.natDegree = 2 * d') {n : ℕ}
    (hn : n ∉ (Finset.range d').image (fun l => 2 * l + 1)) :
    PowerSeries.coeff n (revPS W - revPS (negP W)) = 0 := by
  rcases Nat.even_or_odd n with he | ho
  · exact coeff_revPS_sub_negP_even W he
  · obtain ⟨l, rfl⟩ := ho
    have hl : d' ≤ l := by
      by_contra h
      exact hn (Finset.mem_image.2 ⟨l, Finset.mem_range.2 (by omega), rfl⟩)
    rw [map_sub, coeff_revPS_eq_zero (by omega), coeff_revPS_eq_zero (by rw [natDegree_negP]; omega),
      sub_self]

lemma bdd_rev_sub {W V : ℤ_[p][X]} (hW : Risch.Jac.Padic.Dist W) (hV : Risch.Jac.Padic.Dist V) :
    Risch.Jac.Padic.Bdd (p : ℝ)⁻¹ (revPS W - revPS V) := by
  have := (bdd_revPS_sub_one hW).sub (bdd_revPS_sub_one hV)
  rwa [sub_sub_sub_cancel_right] at this

/-- Summability of `cₙ ℓₙ` (an integral differential, distinguished `W`, `V`). -/
lemma summable_c_ell {ω : PSQ} (hω : Risch.Jac.Padic.Integral ω) {W V : ℤ_[p][X]}
    (hW : Risch.Jac.Padic.Dist W) (hV : Risch.Jac.Padic.Dist V) :
    Summable (fun n => cω ω n * PowerSeries.coeff n (ell W V)) := by
  have hF := Risch.Jac.Padic.growth_of_derivative hω (Risch.Jac.Padic.derivative_integ ω)
  have h := ((res_psum hW hF).1.sub (res_psum hV hF).1)
  refine h.congr fun n => ?_
  rw [← integ_mul_eq, mul_sub]

local notation "E2" => PowerSeries.expand (R := ℤ_[p]) 2 two_ne_zero
local notation "ddz" => PowerSeries.derivative (R := ℤ_[p])

lemma aeval_X_coe {R : Type*} [CommRing R] (q : R[X]) : aeval (PowerSeries.X : PowerSeries R) q = q := by
  rw [aeval_def, ← Polynomial.eval₂_C_X_eq_coe]; rfl

/-- A pair disc's column coefficients in standard form. -/
lemma col_pair (c : ℤ_[p]) (Yinv : PowerSeries ℤ_[p]) (H : ℤ_[p][X]) (l : ℕ) :
    cω (toQ (sh c H * Yinv)) (l + 1) = ((colF c 1 Yinv l H : ℤ_[p]) : ℚ_[p]) := by
  rw [cω, if_neg (Nat.succ_ne_zero l), Nat.add_sub_cancel, PowerSeries.coeff_map]
  simp only [colF, LinearMap.coe_mk, AddHom.coe_mk, mul_one, aeval_X_coe]
  rfl

/-- A Weierstrass disc's column coefficients (odd columns) in standard form. -/
lemma col_wdisc (r : ℤ_[p]) (U0 : PowerSeries ℤ_[p]) (H : ℤ_[p][X]) (l : ℕ) :
    cω (toQ (E2 (PowerSeries.C 2 * aeval (PowerSeries.C r + PowerSeries.X * U0) H *
        ddz (PowerSeries.X * U0)))) (2 * l + 1) =
      ((colF r U0 (PowerSeries.C 2 * ddz (PowerSeries.X * U0)) l H : ℤ_[p]) : ℚ_[p]) := by
  rw [cω, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, PowerSeries.coeff_map,
    PowerSeries.coeff_expand_mul]
  simp only [colF, LinearMap.coe_mk, AddHom.coe_mk, aeval_C_add]
  rw [show PowerSeries.C (2 : ℤ_[p]) * aeval (PowerSeries.X * U0) (H.comp (X + C r)) *
      ddz (PowerSeries.X * U0) = aeval (PowerSeries.X * U0) (H.comp (X + C r)) *
        (PowerSeries.C 2 * ddz (PowerSeries.X * U0)) by ring]
  rfl

/-- The disc at `∞`'s column coefficients (odd columns) in standard form. -/
lemma col_inf (g : ℕ) (U : PowerSeries ℤ_[p]) (H : ℤ_[p][X]) (l : ℕ) :
    cω (toQ (E2 (PowerSeries.C 2 * aeval (PowerSeries.C 0 + PowerSeries.X * U) (-H.reflect (g - 1)) *
        ddz (PowerSeries.X * U)))) (2 * l + 1) =
      ((colInf (g - 1) U (-(PowerSeries.C 2 * ddz (PowerSeries.X * U))) l H : ℤ_[p]) : ℚ_[p]) := by
  rw [cω, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, PowerSeries.coeff_map,
    PowerSeries.coeff_expand_mul]
  simp only [colInf, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add, map_neg]
  rw [show PowerSeries.C (2 : ℤ_[p]) * -aeval (PowerSeries.X * U) (H.reflect (g - 1)) *
      ddz (PowerSeries.X * U) = aeval (PowerSeries.X * U) (H.reflect (g - 1)) *
        -(PowerSeries.C 2 * ddz (PowerSeries.X * U)) by ring]
  rfl

end Risch.JacK
