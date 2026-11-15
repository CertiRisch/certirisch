import Risch.JacK.Contrib
import Risch.JacK.Hensel
import Risch.Jac.Disc.Branch
import Risch.JacK.O2Pkg

/-!
# ADR 0027 K5 (T8): the data at a centre `ζ ∈ F_p`

By the value `f̄(ζ)`: zero (`exists_wpoint`: a root `r` of `f`, `f′(r)` a unit, from `f̄` squarefree and
Hensel), a nonzero square (`exists_pair_branch`: `c`, the branch `Y` with `Y² = f(c + t)`, `Y(0)` a
unit), a nonsquare (`exists_conj_branch`: `QP2` with `a = f(c)`, `s = √a`, `f(c + t) = a·Y₀²`).
-/

open Polynomial

namespace Risch.JacK

open Risch.Jac.Padic (sh)

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝕂" => PadicAlgCl p
local notation "ψ" => algebraMap ℤ_[p] (PadicAlgCl p)
local notation "red" => (PadicInt.toZMod : ℤ_[p] →+* ZMod p)

lemma lift_zmod (ζ : ZMod p) : red (((ζ.val : ℕ) : ℤ_[p])) = ζ := by simp

lemma sh_constantCoeff (c : ℤ_[p]) (f : ℤ_[p][X]) : PowerSeries.constantCoeff (sh c f) = f.eval c := by
  rw [sh, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_zero_eq_eval_zero,
    eval_comp]; simp

/-- The branch at a rational pair centre. -/
lemma exists_pair_branch (hp2 : p ≠ 2) {f : ℤ_[p][X]} {ζ : ZMod p} {b : ZMod p} (hb0 : b ≠ 0)
    (hb : b ^ 2 = (f.map red).eval ζ) :
    ∃ (c : ℤ_[p]) (Y : PowerSeries ℤ_[p]), red c = ζ ∧ Y ^ 2 = sh c f ∧
      IsUnit (PowerSeries.constantCoeff Y) ∧ red (PowerSeries.constantCoeff Y) = b := by
  set c : ℤ_[p] := ((ζ.val : ℕ) : ℤ_[p])
  have hc : red c = ζ := lift_zmod ζ
  have hfc : red (f.eval c) = (f.map red).eval ζ := by
    rw [← hc, eval_map]; exact (eval₂_hom red c).symm
  have hw : IsUnit (f.eval c) := isUnit_iff_red.2 (by rw [hfc, ← hb]; exact pow_ne_zero 2 hb0)
  obtain ⟨y₀, hy, hyu, hyb⟩ := exists_sqrt_unit hp2 hw (b := b) (by rw [hb, hfc])
  obtain ⟨Y, hY, hY0⟩ := Risch.Jac.Padic.exists_branch hp2 (sh c f) hyu (by rw [sh_constantCoeff, hy])
  exact ⟨c, Y, hc, hY, by rw [hY0]; exact hyu, by rw [hY0, hyb]⟩

/-- A root of a squarefree polynomial over a field is simple. -/
lemma deriv_ne_zero_of_squarefree {k : Type*} [Field k] {P : k[X]} (hP : Squarefree P) {t : k}
    (ht : P.IsRoot t) : P.derivative.eval t ≠ 0 := by
  intro h0
  have hP0 : P ≠ 0 := hP.ne_zero
  have h1 : 1 < P.rootMultiplicity t := (one_lt_rootMultiplicity_iff_isRoot hP0).2 ⟨ht, h0⟩
  have h2 : (X - C t) ^ 2 ∣ P := (le_rootMultiplicity_iff hP0).1 h1
  have := hP (X - C t) (by rw [← pow_two]; exact h2)
  exact (not_isUnit_X_sub_C t) this

/-- **The Weierstrass point at a centre** (`f̄(ζ) = 0`, `f̄` squarefree): a root `r` of `f` lifting `ζ`
with `f′(r)` a unit. -/
lemma exists_wpoint {f : ℤ_[p][X]} (hsq : Squarefree (f.map red)) {ζ : ZMod p}
    (hζ : (f.map red).eval ζ = 0) :
    ∃ r : ℤ_[p], f.eval r = 0 ∧ red r = ζ ∧ IsUnit (f.derivative.eval r) := by
  set c : ℤ_[p] := ((ζ.val : ℕ) : ℤ_[p])
  have hc : red c = ζ := lift_zmod ζ
  have hred : ∀ P : ℤ_[p][X], red (P.eval c) = (P.map red).eval ζ := fun P => by
    rw [← hc, eval_map]; exact (eval₂_hom red c).symm
  obtain ⟨r, hr, hrc, hu⟩ := hensel_simple (F := f) (a := c) (by rw [hred]; exact hζ)
    (by rw [hred, ← derivative_map]; exact deriv_ne_zero_of_squarefree hsq hζ)
  exact ⟨r, hr, by rw [hrc, hc], hu⟩

/-- **The conjugate pair data at a centre** (`f̄(ζ)` a nonzero nonsquare): `a = f(c)` (a nonsquare unit),
`s = √a` in `𝕂`, and `Y₀` with `f(c + t) = a·Y₀²`, `Y₀(0) = 1`. -/
lemma exists_conj_branch (hp2 : p ≠ 2) {f : ℤ_[p][X]} {ζ : ZMod p}
    (hne : (f.map red).eval ζ ≠ 0) (hns : ¬ IsSquare ((f.map red).eval ζ)) :
    ∃ (c : ℤ_[p]) (Q : O2.QP2 p) (Y₀ : PowerSeries ℤ_[p]), red c = ζ ∧ Q.a = f.eval c ∧
      sh c f = PowerSeries.C Q.a * Y₀ ^ 2 ∧ PowerSeries.constantCoeff Y₀ = 1 := by
  set c : ℤ_[p] := ((ζ.val : ℕ) : ℤ_[p])
  have hc : red c = ζ := lift_zmod ζ
  have hfc : red (f.eval c) = (f.map red).eval ζ := by rw [← hc, eval_map]; exact (eval₂_hom red c).symm
  have hu : IsUnit (f.eval c) := isUnit_iff_red.2 (by rw [hfc]; exact hne)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (ψ (f.eval c)) (two_pos)
  let Q : O2.QP2 p := ⟨f.eval c, s, hs, hu, by rw [hfc]; exact hns⟩
  obtain ⟨Y₀, hY, hY0⟩ := Risch.Jac.Padic.exists_branch hp2 (PowerSeries.C (↑hu.unit⁻¹ : ℤ_[p]) * sh c f)
    isUnit_one (by rw [map_mul, PowerSeries.constantCoeff_C, sh_constantCoeff, one_pow]; exact hu.val_inv_mul)
  refine ⟨c, Q, Y₀, hc, rfl, ?_, hY0⟩
  rw [hY, ← mul_assoc, ← map_mul, show (f.eval c) * (↑hu.unit⁻¹ : ℤ_[p]) = 1 from hu.mul_val_inv,
    map_one, one_mul]

end Risch.JacK
