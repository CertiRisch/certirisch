import Risch.Tor.Half.Defs

/-!
# ADR 0020 milestone 2 (route S): U14's identities in `L`

The arithmetic behind U14 (`halve_realization`), proved in `L` from `checkHalve` alone. These are
the targeted re-review's lemmas (`~/scratch/review-adr20m2/v2/a/Rev.lean`, 2026-11-21; adopted at
the lead's sign-off, re-review I-1), adapted to v2b's four-conjunct `checkHalve` and renamed:

| here | re-review |
|---|---|
| `checkSrcH_halve` | `rev_checkSrcH_halve` (re-review L-1: why v2b drops the conjunct) |
| `halve_srcVal_arith` | `rev_srcVal_arith` |
| `halve_rad_arith` | `rev_rad_arith` |
| `halve_xderiv_arith` | `rev_xderiv_arith` |
| `halve_stable_g` | `rev_stable_g` |
| `halve_stable_xy` | `rev_stable_xy` |

The source value goes through `toH_sound`, not `srcVal_eq` (which takes `checkCurve`; re-review
I-1), and `D`-stability for `x·y` comes from `rad` and the chain rule, with no `P ≠ 0`.
-/

universe u

set_option linter.unusedSectionVars false

namespace Risch.Tor

open Risch Risch.Run Risch.G0 Risch.Hyp Risch.HypK
open scoped Differential

/-- The computed cubic's source is always its stored integrand: `checkSrcH (halve inp)` holds for
every input (through ADR 0024's `toH_lvlXY`). So v2b's `checkHalve` does not check it (re-review
L-1), and `checkTor (halve inp)` runs it anyway. -/
theorem checkSrcH_halve (inp : HypInput) : checkSrcH (halve inp) = true := by
  simp [checkSrcH, halve, xyTimesY, toH, Risch.Route.toH_lvlXY, HElt.mul]

/-- `XYExpr.eval` commutes with field homomorphisms. -/
theorem XYExpr.eval_map {M N : Type*} [Field M] [Field N] (φ : M →+* N) (x y : M) (θ : ℕ → M) :
    ∀ e : XYExpr, φ (e.eval x y θ) = e.eval (φ x) (φ y) (φ ∘ θ)
  | .x => rfl
  | .y => rfl
  | .gen _ => rfl
  | .rat q => by simp [XYExpr.eval]
  | .add a b => by simp [XYExpr.eval, XYExpr.eval_map φ x y θ a, XYExpr.eval_map φ x y θ b]
  | .neg a => by simp [XYExpr.eval, XYExpr.eval_map φ x y θ a]
  | .mul a b => by simp [XYExpr.eval, XYExpr.eval_map φ x y θ a, XYExpr.eval_map φ x y θ b]
  | .inv a => by simp [XYExpr.eval, XYExpr.eval_map φ x y θ a]
  | .pow a k => by simp [XYExpr.eval, XYExpr.eval_map φ x y θ a]

variable {C L : Type u} [Field C] [IsAlgClosed C] [CharZero C] [Field L] [Differential L]
  [Algebra C L]

/-- `x ≠ 0` in a realization (`x′ = 1`). -/
theorem ev_x_ne_zero {inp : HypInput} (R : HypRealization inp C L) :
    R.ev (Lvl.x 0) ≠ 0 := by
  intro h0; have := R.x_deriv; rw [h0] at this; simp at this

/-- `2 ≠ 0` in `L` (`C → L` is injective and `C` has characteristic `0`). -/
theorem two_ne_zero_of_algebra (C : Type u) [Field C] [CharZero C] [Algebra C L] :
    (2 : L) ≠ 0 := by
  intro h0; apply (two_ne_zero : (2 : C) ≠ 0); apply (algebraMap C L).injective
  rw [map_ofNat, map_zero]; exact h0

/-- The scale `s = (2x)⁻¹` is nonzero. -/
theorem sH_ne_zero {inp : HypInput} (R : HypRealization inp C L) : sH R ≠ 0 :=
  inv_ne_zero (mul_ne_zero (two_ne_zero_of_algebra C) (ev_x_ne_zero R))

/-- `sqHom x = x²`. -/
theorem sqHom_x : sqHom (Lvl.x 0) = Lvl.x 0 ^ 2 := by
  rw [sqHom, substHom_apply, subst_x _ one_le_degX_sq]

/-- U14's source-value arithmetic, in `L`: the computed cubic's source at `x̃ = x²`, `ỹ = x·y` is
`(2x)⁻¹` times the quartic's source value. Uses only `checkHalve` (re-review's
`rev_srcVal_arith`). -/
theorem halve_srcVal_arith {inp : HypInput} (hh : checkHalve inp = true)
    (R : HypRealization inp C L) :
    (halve inp).src.eval (R.ev (sqHom (Lvl.x 0))) (R.ev (Lvl.x 0) * R.y) (fun _ => 0) =
      sH R * R.srcVal := by
  simp only [checkHalve, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hs, hA⟩, -⟩, hB⟩ := hh
  have hx := ev_x_ne_zero R
  have h2 : (2 : L) ≠ 0 := two_ne_zero_of_algebra C
  have hsv : R.srcVal = R.ev inp.A + R.ev inp.B * R.y := by
    unfold checkSrcH at hs
    split at hs
    · rename_i u hu
      simp only [decide_eq_true_eq] at hs
      rw [HypRealization.srcVal, toH_sound R hu, hs.1, hs.2]
    · exact absurd hs (by simp)
  rw [hsv, hA, map_zero, zero_add]
  have he := Risch.Route.eval_lvlXY (R.ev.comp sqHom) (R.ev (Lvl.x 0) * R.y) (fun _ => 0)
    (halfRat inp.B / (2 * Lvl.x 0))
  simp only [RingHom.comp_apply] at he
  simp only [halve, xyTimesY, XYExpr.eval]
  rw [he]
  have hsq : sqHom (halfRat inp.B / (2 * Lvl.x 0)) = inp.B / (2 * Lvl.x 0 ^ 2) := by
    have h1 : sqHom (halfRat inp.B) = inp.B := by rw [sqHom, substHom_apply, hB]
    have h2' : sqHom (2 * Lvl.x 0) = 2 * Lvl.x 0 ^ 2 := by
      rw [map_mul, sqHom_x, map_ofNat]
    rw [map_div₀, h1, h2']
  rw [hsq, sH, map_div₀, map_mul, map_pow, map_ofNat]
  field_simp

/-- U14's `rad`, in `L`: `(x·y)² = ev(x̃·Q(x̃))` at `x̃ = x²`. Uses only `checkHalve`
(re-review's `rev_rad_arith`). -/
theorem halve_rad_arith {inp : HypInput} (hh : checkHalve inp = true)
    (R : HypRealization inp C L) :
    (R.ev (Lvl.x 0) * R.y) ^ 2 = R.ev (sqHom (halve inp).P) := by
  simp only [checkHalve, Bool.and_eq_true, decide_eq_true_eq] at hh
  obtain ⟨⟨-, hP⟩, -⟩ := hh
  simp only [halve, map_mul, sqHom_x]
  rw [show sqHom (halfRat inp.P) = inp.P by rw [sqHom, substHom_apply, hP], mul_pow, R.rad,
    map_pow]

/-- U14's `x_deriv`, in `L`: `s·(x²)′ = 1` with `s = (2x)⁻¹` (re-review's `rev_xderiv_arith`). -/
theorem halve_xderiv_arith {inp : HypInput} (R : HypRealization inp C L) :
    sH R * (R.ev (sqHom (Lvl.x 0)))′ = 1 := by
  have hx := ev_x_ne_zero R
  have h2 : (2 : L) ≠ 0 := two_ne_zero_of_algebra C
  rw [sqHom_x, map_pow, sH, pow_two, Derivation.leibniz, R.x_deriv]
  simp only [smul_eq_mul, mul_one]
  field_simp
  ring

/-- U14's `D`-stability for `g(x²)`, in `L`: `s·(g(x²))′ = (Dg)(x²)` (re-review's
`rev_stable_g`). -/
theorem halve_stable_g {inp : HypInput} (R : HypRealization inp C L) (g : Lvl 0) :
    sH R * (R.ev (sqHom g))′ = R.ev (sqHom (D0 g)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap C L).injective
  have hcr := chain_rule0 (R.ev.comp sqHom) g
  simp only [RingHom.comp_apply] at hcr
  rw [hcr, mul_comm, mul_assoc, mul_comm _ (sH R), halve_xderiv_arith R, mul_one, D0]

/-- U14's `D`-stability for `x·y`, in `L`: `s·(x·y)′ = (P₃′/(2P₃))(x²)·(x·y)`, from `rad` and
`halve_stable_g` (no `P ≠ 0` needed). Uses only `checkHalve` (re-review's `rev_stable_xy`). -/
theorem halve_stable_xy {inp : HypInput} (hh : checkHalve inp = true)
    (R : HypRealization inp C L) :
    sH R * (R.ev (Lvl.x 0) * R.y)′ =
      R.ev (sqHom (D0 (halve inp).P / (2 * (halve inp).P))) * (R.ev (Lvl.x 0) * R.y) := by
  have h2 : (2 : L) ≠ 0 := two_ne_zero_of_algebra C
  by_cases hw : R.ev (Lvl.x 0) * R.y = 0
  · rw [hw]; simp
  · have h1 := halve_stable_g R (halve inp).P
    rw [← halve_rad_arith hh R] at h1
    have e1 : R.ev (sqHom (2 * (halve inp).P)) = 2 * (R.ev (Lvl.x 0) * R.y) ^ 2 := by
      rw [map_mul sqHom, map_ofNat sqHom, map_mul R.ev, map_ofNat R.ev, ← halve_rad_arith hh R]
    have hsq : ∀ w : L, (w ^ 2)′ = 2 * w * w′ := fun w => by
      rw [pow_two, Derivation.leibniz]; simp only [smul_eq_mul]; ring
    rw [map_div₀ sqHom, map_div₀ R.ev, e1, ← h1, hsq]
    field_simp
    rw [eq_div_iff hw]
    ring

end Risch.Tor
