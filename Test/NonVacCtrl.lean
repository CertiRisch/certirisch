import Risch

/-!
# ADR 0030: statement-level controls (Appendix C of the signed-off draft v2) and the model-level
control (review L-2)

**Appendix C.** S1 (`modelCheck_sound`, proved) forces the checker to reject every certificate for
inputs undefined in every structure: `1/(x − x)` and `√(−1)`.

**The model-level control** (ADR 0030 §3, at M3). For `√x`'s checked state (the tower
`ℚ(x)(log x)`, one root `r² = x`), the named model has `X ∉ S.A`: `exp X` is undefined there. So the
model is not one in which everything is defined. (If `X = k·ℓ/2`, `ℓ = log x`, then `X′ = 1` gives
`2X = k`, a constant: `X′ = 0`.)
-/

namespace Risch.NonVac.Ctrl

open Risch Risch.Build Risch.NonVac

def sq (a : Expr) : Expr := .exp (.mul (.rat (1/2)) (.log a))
def sub' (a b : Expr) : Expr := .add a (.neg b)

/-- `1/(x − x)` is defined in no structure. -/
theorem undef_inv {L : Type} [Field L] [Differential L] (S : ExpLog L) (X : L) :
    ¬ (Expr.inv (sub' .x .x)).Defined S X := by
  rintro ⟨-, h⟩; apply h; show X + -X = 0; ring

/-- `√(−1)` is defined in no structure of characteristic `0` (`−1 ∉ P`). -/
theorem undef_sqrt_neg_one {L : Type} [Field L] [Differential L] [CharZero L] (S : ExpLog L)
    (X : L) : ¬ (sq (.rat (-1))).Defined S X := by
  rintro ⟨⟨-, ⟨-, hP⟩⟩, -⟩
  apply S.neg_one_not_mem_P
  have h : (Expr.rat (-1)).eval S X = -1 := by show ((-1 : ℚ) : L) = -1; push_cast; rfl
  rw [← h]; exact hP

/-- **Control (S1 ⇒ rejection).** No certificate is accepted for `1/(x − x)`. -/
theorem never_inv (c : MCert) : modelCheck (.inv (sub' .x .x)) c = false := by
  by_contra h
  obtain ⟨L, _, _, _, S, X, -, -, -, -, hdef⟩ := modelCheck_hmod (Bool.not_eq_false _ ▸ h)
  exact undef_inv S X hdef

/-- **Control (S1 ⇒ rejection).** No certificate is accepted for `√(−1)`. -/
theorem never_sqrt_neg_one (c : MCert) : modelCheck (sq (.rat (-1))) c = false := by
  by_contra h
  obtain ⟨L, _, _, _, S, X, -, -, -, -, hdef⟩ := modelCheck_hmod (Bool.not_eq_false _ ▸ h)
  have : CharZero L :=
    charZero_of_injective_algebraMap (algebraMap (AlgebraicClosure ℚ) L).injective
  exact undef_sqrt_neg_one S X hdef

end Risch.NonVac.Ctrl

namespace Risch.NonVac.ModelCtrl

open Risch Risch.Build Risch.NonVac
open scoped Differential

/-- `ℚ(x)(log x)`. -/
def logX : Tower 1 := Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0))

theorem logX_regular : IsRegularTower logX :=
  (IsRegularTower.snoc_log_iff IsRegularTower.base (Lvl.x_ne_zero 0)).mpr fun v => by
    rw [Tower.D_base_x]; exact Tower.base_D_ne_inv_x v

/-- `√x`'s checked state: tower `ℚ(x)(log x)`, one root `r² = x` (witness `root 2 [1]`). -/
abbrev sx : MSt := ⟨1, logX, 1, [⟨2, Lvl.x 1⟩], [(2, [1])], []⟩

/-- The checker's state on `√x` has this level, root count and root data. -/
def sqrtX : Expr := .exp (.mul (.rat (1/2)) (.log .x))
#guard (match modelCheckE sqrtX ⟨[(0, .plain), (1, .plain), (2, .gen), (3, .plain), (4, .root 2 [1])]⟩ with
  | .ok s => (s.n, s.m, s.roots)
  | .error _ => (0, 0, [])) == (1, 1, [(2, [1])])

theorem sx_D : rootD sx = 2 := rfl

attribute [local instance] charZeroMO baseDiff fieldDiff fieldDiffAlg

theorem deriv_inv_two {L : Type*} [Field L] [CharZero L] [Differential L] : ((2 : L)⁻¹)′ = 0 := by
  have h : ((2 : L) * (2 : L)⁻¹)′ = 0 := by rw [mul_inv_cancel₀ two_ne_zero, Derivation.map_one_eq_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show (2 : L) = ((2 : ℕ) : L) by norm_num, Derivation.map_natCast, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- **The model-level control.** In the named model of `√x`'s state, `X ∉ A`. -/
theorem sqrtx_X_not_mem_A (C : Type) [Field C] [CharZero C] :
    letI := fieldDiff C sx
    modelX C sx ∉ (modelS C sx logX_regular (by rw [sx_D]; norm_num)).A := by
  intro hX
  let _ : CharZero (MO C sx.n) := charZeroMO C sx
  let _ : Differential (MO C sx.n) := baseDiff C sx
  let _ : Differential (modelField C sx) := fieldDiff C sx
  have _ := fieldDiffAlg C sx
  obtain ⟨k, hk⟩ := mem_range_zcombHom.mp hX
  set X := modelX C sx with hXdef
  set ℓ := ιM C sx (emb C sx.n (Lvl.t 0)) with hℓdef
  have hX1 : X′ = 1 := model_X_deriv C sx
  have hX0 : X ≠ 0 := by intro h0; rw [h0, Derivation.map_zero] at hX1; exact zero_ne_one hX1
  -- ℓ′ = 1/X
  have hℓ : ℓ′ = X⁻¹ := by
    rw [hℓdef, deriv_ιM_emb]
    show ιM C sx (emb C 1 ((Tower.base.snoc (.log (Lvl.x 0) (Lvl.x_ne_zero 0))).D (Lvl.t 0))) = _
    rw [Tower.D_log_t, Tower.D_base_x, one_div, map_inv₀, map_inv₀, map_inv₀]
    rfl
  -- X = k₀·ℓ/2
  have hθ : thetaM C sx 0 = ℓ / 2 := by
    simp only [thetaM, sx_D]
    show ιM C sx (emb C 1 (logX.theta 0)) / ((2 : ℕ) : modelField C sx) = _
    simp [logX, Tower.theta, hℓdef]
    rfl
  have e : X = (k 0 : modelField C sx) * (ℓ / 2) := by
    rw [← hk]; simp [zcomb, hθ]
  -- differentiate: 1 = k₀ / (2X), so X = k₀/2, a constant
  have d : X′ = (k 0 : modelField C sx) * (ℓ′ / 2) := by
    rw [e, Derivation.leibniz, Derivation.map_intCast, smul_zero, add_zero, smul_eq_mul,
      div_eq_mul_inv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [deriv_inv_two, mul_zero, zero_add]; ring
  rw [hX1, hℓ] at d
  have hconst : X = (k 0 : modelField C sx) / 2 := by
    field_simp at d ⊢; linear_combination d
  have : X′ = 0 := by
    rw [hconst, div_eq_mul_inv, Derivation.leibniz, Derivation.map_intCast, smul_zero, add_zero,
      smul_eq_mul]
    rw [deriv_inv_two, mul_zero]
  rw [hX1] at this; exact one_ne_zero this

end Risch.NonVac.ModelCtrl
