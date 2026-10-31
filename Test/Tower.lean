import Risch.Tower.Uniqueness

/-!
# S11 sanity tests for the reference levels (ADR 0005, P2)

Proved through the value lemmas of `Tower.D` and through `Frac.toRF`, not by kernel
evaluation (evaluating reduced fractions would compute gcds). Negative controls are
proved inequalities.
-/

namespace Risch.TowerTest

open Risch

/-! The recursion unfolds definitionally, instances included. -/
example (n : ℕ) : Lvl (n + 1) = Frac (Lvl n) := rfl
example (n : ℕ) : (inferInstance : Field (Lvl (n + 1))) = (inferInstance : Field (Frac (Lvl n))) :=
  rfl
example (n : ℕ) : Model (n + 1) = RatFunc (Model n) := rfl

/-! Negative control (S11 sign-off, review P2–P3 L-2): the levels are distinct types,
so `Lvl (n+1) = Lvl n` is not provable by `rfl`. -/
example : True := by
  fail_if_success
    have : ∀ n : ℕ, Lvl (n + 1) = Lvl n := fun _ => rfl
  trivial

/-! `toModel` agrees with the `ℚ`-casts (S11, review L-3; review P2–P3 L-2). -/
example (n : ℕ) (q : ℚ) : toModel n (q : Lvl n) = (q : Model n) := map_ratCast _ q
example (q : ℚ) : toModel 1 (q : Lvl 1) = (q : Model 1) := map_ratCast _ q

/-! Equality is semantic: `1/2 = 2/4`. -/
example : (1 : Lvl 1) / 2 = 2 / 4 := by norm_num

/-- `ℚ(x)(log x)`. -/
def logX : Tower 1 := .snoc .base (.log (Lvl.x 0) (Lvl.x_ne_zero 0))
/-- `ℚ(x)(exp(x²))`. -/
def gauss : Tower 1 := .snoc .base (.exp (Lvl.x 0 ^ 2))
/-- `ℚ(x)(log x)(log log x)`. -/
def logLogX : Tower 2 := .snoc logX (.log (Lvl.t 0) (Lvl.t_ne_zero 0))

/-! `x′ = 1`, at levels 0, 1 and 2. -/
example : Tower.base.D (Lvl.x 0) = 1 := Tower.D_base_x
example : logX.D (Lvl.x 1) = 1 := by
  simp [logX]
example : logLogX.D (Lvl.x 2) = 1 := by
  simp [logLogX, logX]

/-! `(log x)′ = 1/x`. -/
theorem logX_D_t : logX.D (Lvl.t 0) = 1 / Lvl.x 1 := by
  simp [logX]

/-! `(exp(x²))′ = 2x·exp(x²)`. -/
example : gauss.D (Lvl.t 0) = Lvl.up (2 * Lvl.x 0) * Lvl.t 0 := by
  simp only [gauss, Tower.D_exp_t, Derivation.leibniz_pow, Tower.D_base_x]
  congr 2
  simp only [smul_eq_mul, mul_one, nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-! `(log log x)′ = 1/(x·log x)`. -/
example : logLogX.D (Lvl.t 1) = 1 / (Lvl.x 2 * Lvl.up (Lvl.t 0)) := by
  simp only [logLogX, Tower.D_log_t, logX_D_t, Lvl.x_succ, map_div₀, map_one]
  rw [div_div]

/-! Negative controls. -/
-- `(log x)′ ≠ 0`
example : logX.D (Lvl.t 0) ≠ 0 := by
  rw [logX_D_t, one_div]
  exact inv_ne_zero (Lvl.x_ne_zero 1)
-- `(log x)′ ≠ 1`: the derivation is not `d/dt`
example : logX.D (Lvl.t 0) ≠ 1 := by
  rw [logX_D_t, Lvl.x_succ, ← map_one (Lvl.up (n := 0)), ← map_div₀]
  refine Lvl.up_injective.ne fun h => ?_
  have hx : Lvl.x 0 = 1 := ((div_eq_one_iff_eq (Lvl.x_ne_zero 0)).mp h).symm
  exact Frac.X_ne_C (1 : ℚ) (hx.trans (map_one Frac.C).symm)
-- `x′ ≠ 0`: the base derivation is not zero
example : Tower.base.D (Lvl.x 0) ≠ 0 := by
  rw [Tower.D_base_x]; exact one_ne_zero
-- `t` is not a constant of the level below (transcendence)
example (a : Lvl 0) : Lvl.t 0 ≠ Lvl.up a := Lvl.t_ne_up a

/-! `toModel` commutes with `D` (deferred from P2; part of P3's exit). The model
derivation is defined independently (Phase 2's monomial derivation at each step). -/
example {n : ℕ} (T : Tower n) (a : Lvl n) : toModel n (T.D a) = Model.D T (toModel n a) :=
  toModel_D T a
-- On `log x`: the model derivation sends `toModel t` to `toModel (1/x)`.
example : Model.D logX (toModel 1 (Lvl.t 0)) = toModel 1 (1 / Lvl.x 1) := by
  rw [← toModel_D, logX_D_t]
-- Negative control: not to `toModel 1`.
example : Model.D logX (toModel 1 (Lvl.t 0)) ≠ toModel 1 1 := by
  rw [← toModel_D]
  exact (toModel 1).injective.ne (by
    rw [logX_D_t, Lvl.x_succ, ← map_one (Lvl.up (n := 0)), ← map_div₀]
    refine Lvl.up_injective.ne fun h => ?_
    have hx : Lvl.x 0 = 1 := ((div_eq_one_iff_eq (Lvl.x_ne_zero 0)).mp h).symm
    exact Frac.X_ne_C (1 : ℚ) (hx.trans (map_one Frac.C).symm))

/-! `Tower.D_unique` (review P2–P3 I-2): the values on the generators fix `T.D`. -/
example (D' : Derivation ℤ (Lvl 1) (Lvl 1)) (hx : D' (Lvl.up (Lvl.x 0)) = 1)
    (ht : D' (Lvl.t 0) = Lvl.up (1 / Lvl.x 0)) : D' = logX.D := by
  apply Tower.D_unique
  intro i
  induction i using Fin.lastCases with
  | last => rw [Lvl.gens_last, ht, logX, Tower.D_log_t, Tower.D_base_x]
  | cast i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [Lvl.gens_castSucc]
    change D' (Lvl.up (Lvl.x 0)) = logX.D (Lvl.up (Lvl.x 0))
    rw [hx, logX, Tower.D_up, Tower.D_base_x, map_one]

/-- Negative control: a derivation with a different value on a generator is not `T.D`
(the zero derivation has `x′ = 0`). -/
example : (0 : Derivation ℤ (Lvl 0) (Lvl 0)) ≠ Tower.base.D := fun h => by
  have := congrArg (fun D : Derivation ℤ (Lvl 0) (Lvl 0) => D (Lvl.x 0)) h
  simp only [Derivation.zero_apply, Tower.D_base_x] at this
  exact zero_ne_one this

/-! `MD_log_t`, `MD_exp_t` (review P2–P3 I-3), over `F = ℚ`. -/
example : MD ℚ logX (RatFunc.X : RatFunc (MO ℚ 0)) =
    RatFunc.C (MD ℚ Tower.base (emb ℚ 0 (Lvl.x 0)) / emb ℚ 0 (Lvl.x 0)) :=
  MD_log_t ℚ _ _ _
example : MD ℚ gauss (RatFunc.X : RatFunc (MO ℚ 0)) =
    RatFunc.C (MD ℚ Tower.base (emb ℚ 0 (Lvl.x 0 ^ 2))) * RatFunc.X :=
  MD_exp_t ℚ _ _
/-- Negative control: in the model of `log x`, `t′ ≠ 0`. -/
example : MD ℚ logX (RatFunc.X : RatFunc (MO ℚ 0)) ≠ 0 := by
  intro h0
  have h := (MD_log_t ℚ Tower.base (Lvl.x 0) (Lvl.x_ne_zero 0)).symm.trans h0
  rw [← emb_D, Tower.D_base_x, map_one] at h
  have h' : (RatFunc.C (1 / emb ℚ 0 (Lvl.x 0)) : RatFunc (MO ℚ 0)) = RatFunc.C 0 :=
    h.trans (map_zero _).symm
  exact one_div_ne_zero ((map_ne_zero _).mpr (Lvl.x_ne_zero 0)) (RatFunc.C_injective h')

end Risch.TowerTest
