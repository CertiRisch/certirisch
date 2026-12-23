import Risch.Printed.Semantics
import Risch.Trig.T0
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Risch.G0K.Param

/-!
# ADR 0074: proved displays, the checker's library core (frozen draft, for sign-off)

A printed answer `d : DForm` (ADR 0072's F1) is checked **exactly** against the integrand `fD : DExpr`: the symbolic
derivative of the display (`derivD`) and the integrand are encoded into a field where equality is decidable, and
compared. Where the check passes, the display is an antiderivative on every set where `defCond` holds (D-S3): the
display itself is the witness (rule 9c). Part 1 (trig): `ℚ(i)(E)`, `E = e^{iqx}`, the encoding of ADR 0075's T0.
Part 2 (radicals): `ℚ(x)[y]/(yⁿ − p)`, inverses as witnesses (`Risch/Display/Radical.lean`).

Definitions for sign-off: D-1 `derivD`, D-2 `Cond`, `Cond.Holds`, `defCond`, D-3 `linX`, `trigMults`, `encT`, D-5T
`checkT`, and the evaluation `evalE` used by D-S2T. Statements: D-S1 `derivD_hasDerivAt`, D-S2T `encT_sound`, D-S3T
`checkT_antiderivOn`.
-/

namespace Risch.Display

open Risch Risch.Printed Risch.Trig Risch.Trig.T0

/-! ## D-1: the symbolic derivative -/

/-- **D-1.** The derivative of a printed formula in `x` (parameters and constants have derivative `0`). The chain rule
throughout, with `(c·a)′ = c·a′` for a rational `c` (no `0·x` term is left); `log |a|` is differentiated as `a′/a` (where `a ≠ 0`), so no `abs` is left; `zpow a 0` has derivative
`0` (no `a⁻¹` appears); `floor` has derivative `0` (off its jumps, `defCond`). -/
def derivD : DExpr → DExpr
  | .x => .rat 1
  | .param _ | .rat _ | .pi | .algRoot _ _ | .floor _ => .rat 0
  -- the curve variable: never used here (`defCond .y` is unsatisfiable); its derivative is `IsBranch.hasDerivAt`'s
  | .y => .rat 0
  | .add a b => .add (derivD a) (derivD b)
  | .mul (.rat c) a => .mul (.rat c) (derivD a)
  | .mul a b => .add (.mul (derivD a) b) (.mul a (derivD b))
  | .neg a => .neg (derivD a)
  | .inv a => .neg (.mul (derivD a) (.inv (.zpow a 2)))
  | .zpow a k => if k = 0 then .rat 0 else .mul (.mul (.rat k) (.zpow a (k - 1))) (derivD a)
  | .rpow a q => .mul (.mul (.rat q) (.rpow a (q - 1))) (derivD a)
  | .exp a => .mul (.exp a) (derivD a)
  | .log (.abs a) => .mul (derivD a) (.inv a)
  | .log a => .mul (derivD a) (.inv a)
  | .abs a => .mul (.mul a (.inv (.abs a))) (derivD a)
  | .sin a => .mul (.cos a) (derivD a)
  | .cos a => .neg (.mul (.sin a) (derivD a))
  | .tan a => .mul (.zpow (.sec a) 2) (derivD a)
  | .cot a => .neg (.mul (.zpow (.csc a) 2) (derivD a))
  | .sec a => .mul (.mul (.sec a) (.tan a)) (derivD a)
  | .csc a => .neg (.mul (.mul (.csc a) (.cot a)) (derivD a))
  | .sinh a => .mul (.cosh a) (derivD a)
  | .cosh a => .mul (.sinh a) (derivD a)
  | .tanh a => .mul (.zpow (.sech a) 2) (derivD a)
  | .coth a => .neg (.mul (.zpow (.csch a) 2) (derivD a))
  | .sech a => .neg (.mul (.mul (.sech a) (.tanh a)) (derivD a))
  | .csch a => .neg (.mul (.mul (.csch a) (.coth a)) (derivD a))
  | .arctan a => .mul (derivD a) (.inv (.add (.rat 1) (.zpow a 2)))
  | .arcsin a => .mul (derivD a) (.inv (.rpow (.add (.rat 1) (.neg (.zpow a 2))) (1 / 2)))
  | .arccos a => .neg (.mul (derivD a) (.inv (.rpow (.add (.rat 1) (.neg (.zpow a 2))) (1 / 2))))

/-! ## D-2: where the display is defined and differentiable -/

/-- **D-2.** One condition at a point. -/
inductive Cond where
  | ne0 (a : DExpr)
  | pos (a : DExpr)
  | cosNe0 (a : DExpr)
  | sinNe0 (a : DExpr)
  | absLt1 (a : DExpr)
  | nonInt (a : DExpr)
  | rootOK (P : Polynomial ℚ) (k : ℕ)
  /-- an element of `ℚ(x)` the encoding introduces (part 2's witnesses): its reduced denominator is nonzero -/
  | denNe0 (c : Lvl 0)

/-- **D-2.** What a condition says at `t`. -/
def Cond.Holds (env : ℕ → ℝ) (t : ℝ) : Cond → Prop
  | .ne0 a => a.val env t ≠ 0
  | .pos a => 0 < a.val env t
  | .cosNe0 a => Real.cos (a.val env t) ≠ 0
  | .sinNe0 a => Real.sin (a.val env t) ≠ 0
  | .absLt1 a => |a.val env t| < 1
  | .nonInt a => ∀ n : ℤ, a.val env t ≠ n
  | .rootOK P k => P ≠ 0 ∧ k < (realRoots P).length
  | .denNe0 c => ((show Frac ℚ from c).1.den : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) t ≠ 0

/-- **D-2.** The conditions of a formula, from every subterm: a divisor (and a negative power's base) nonzero; a `log`'s
and a rational power's base positive; an `abs`'s argument nonzero (`|·|` is not differentiable at `0`); `tan`, `sec`
off the zeros of `cos`, `cot`, `csc` off those of `sin`; `coth`, `csch` off `0`; `arcsin` on `(−1, 1)`; a `floor`'s
argument off the integers (its jumps); an `algRoot`'s root exists. Every denominator the encodings introduce is one of
these: `tan`'s and `sec`'s `cos`, `cot`'s and `csc`'s `sin`, and the formula's own divisors (D-S2's proof: the reduced
form's denominator divides their product). -/
def defCond : DExpr → List Cond
  | .x | .param _ | .rat _ | .pi => []
  | .algRoot P k => [.rootOK P k]
  | .add a b | .mul a b => defCond a ++ defCond b
  | .neg a | .exp a | .sin a | .cos a | .sinh a | .cosh a | .tanh a | .sech a | .arctan a => defCond a
  | .inv a => .ne0 a :: defCond a
  | .zpow a k => (if k < 0 then [.ne0 a] else []) ++ defCond a
  | .rpow a _ | .log a => .pos a :: defCond a
  | .abs a => .ne0 a :: defCond a
  | .tan a | .sec a => .cosNe0 a :: defCond a
  | .cot a | .csc a => .sinNe0 a :: defCond a
  | .coth a | .csch a => .ne0 a :: defCond a
  | .arcsin a => .absLt1 a :: defCond a
  | .arccos a => .absLt1 a :: defCond a
  | .floor a => .nonInt a :: defCond a
  -- the curve variable: an unsatisfiable condition (`0 ≠ 0`), not an empty list, so `conds_defined` holds with
  -- `DefinedAt .y = False` (the analytic session's review of the draft)
  | .y => [.ne0 (.rat 0)]

/-- Every condition holds at `t`. -/
def CondsAt (env : ℕ → ℝ) (t : ℝ) (cs : List Cond) : Prop := ∀ c ∈ cs, c.Holds env t

/-! ## D-3: the trig encoding into `ℚ(i)(E)`, `E = e^{iqx}` -/

/-- **D-3.** A linear argument `r·x` (`r ∈ ℚ`): its `r`. -/
def linX : DExpr → Option ℚ
  | .x => some 1
  | .mul (.rat c) a => (c * ·) <$> linX a
  | .mul a (.rat c) => (· * c) <$> linX a
  | .neg a => (- ·) <$> linX a
  | .add a b => do pure ((← linX a) + (← linX b))
  | _ => none

/-- **D-3.** The multiples `r` of the trig functions' arguments. -/
def trigMults : DExpr → List ℚ
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => (linX a).toList ++ trigMults a
  | .add a b | .mul a b => trigMults a ++ trigMults b
  | .neg a | .inv a | .zpow a _ | .rpow a _ | .exp a | .log a | .abs a | .sinh a | .cosh a | .tanh a | .coth a
  | .sech a | .csch a | .arctan a | .arcsin a | .arccos a | .floor a => trigMults a
  | .y => []
  | _ => []

/-- `sin(rx)` in `ℚ(i)(E)`: `(E^k − E^{−k})/(2i)`, `k = r/q` (computable; ADR 0075's `sinV`). -/
def sinE (q r : ℚ) : LvlK QI 0 :=
  (LvlK.x 0 ^ (r / q).num - LvlK.x 0 ^ (-(r / q).num)) * (LvlK.const 2 * LvlK.const ι)⁻¹
/-- `cos(rx)`: `(E^k + E^{−k})/2` (ADR 0075's `cosV`). -/
def cosE (q r : ℚ) : LvlK QI 0 :=
  (LvlK.x 0 ^ (r / q).num + LvlK.x 0 ^ (-(r / q).num)) * LvlK.const ((1 / 2 : ℚ) : QI)

theorem sinE_eq (q r : ℚ) : sinE q r = sinV q r := rfl
theorem cosE_eq (q r : ℚ) : cosE q r = cosV q r := rfl

/-- `r/q ∈ ℤ` and `r ≠ 0`: the multiple `r` is a nonzero integer multiple of `q`. -/
def okMult (q r : ℚ) : Bool := r != 0 && (r / q).den == 1

/-- **D-3.** The encoding into `ℚ(i)(E)` (`sinE`, `cosE`: ADR 0075's `sinV`, `cosV`): rational constants, `+ · − ⁻¹`, integer powers,
and the six trig functions of `r·x` (`r/q ∈ ℤ`, `r ≠ 0`); `none` otherwise (`x` outside a trig function, `exp`, `log`,
`abs`, `rpow`, `π`, parameters, …). -/
def encT (q : ℚ) : DExpr → Option (LvlK QI 0)
  | .rat c => some (LvlK.const (c : QI))
  | .add a b => do pure ((← encT q a) + (← encT q b))
  | .mul a b => do pure ((← encT q a) * (← encT q b))
  | .neg a => (- ·) <$> encT q a
  | .inv a => (·⁻¹) <$> encT q a
  | .zpow a k => (· ^ k) <$> encT q a
  | .sin a => do let r ← linX a; if okMult q r then pure (sinE q r) else none
  | .cos a => do let r ← linX a; if okMult q r then pure (cosE q r) else none
  | .tan a => do let r ← linX a; if okMult q r then pure (sinE q r * (cosE q r)⁻¹) else none
  | .cot a => do let r ← linX a; if okMult q r then pure (cosE q r * (sinE q r)⁻¹) else none
  | .sec a => do let r ← linX a; if okMult q r then pure (cosE q r)⁻¹ else none
  | .csc a => do let r ← linX a; if okMult q r then pure (sinE q r)⁻¹ else none
  | _ => none

/-! ## D-5T: the check -/

/-- **D-5T.** The trig check: no root sums, and the display's derivative and the integrand have the same encoding, with
`q` the gcd of their multiples (ADR 0022's `chooseQ`). -/
def checkT (d : DForm) (fD : DExpr) : Bool :=
  d.sums.isEmpty &&
    match chooseQ (trigMults (derivD d.main) ++ trigMults fD) with
    | none => false
    | some q =>
      match encT q (derivD d.main), encT q fD with
      | some u, some v => u == v
      | _, _ => false

/-! ## The evaluation at a point -/

/-- `i ↦ i`: `ℚ(i) → ℂ`. -/
noncomputable def σI : QI →+* ℂ :=
  (QF.liftF (A := ℂ) Complex.I (by simp)).toRingHom

/-- The value of `c ∈ ℚ(i)(E)` at `E = e^{iqt}`: its reduced numerator over its reduced denominator. -/
noncomputable def evalE (q t : ℝ) (c : LvlK QI 0) : ℂ :=
  let E := Complex.exp (Complex.I * (q * t))
  ((show Frac QI from c).1.num : Polynomial QI).eval₂ σI E / ((show Frac QI from c).1.den : Polynomial QI).eval₂ σI E

/-! ## Proofs -/

section Proofs


theorem condsAt_append {env : ℕ → ℝ} {t : ℝ} {a b : List Cond} :
    CondsAt env t (a ++ b) ↔ CondsAt env t a ∧ CondsAt env t b := by
  simp only [CondsAt, List.mem_append]; exact ⟨fun h => ⟨fun c hc => h c (Or.inl hc), fun c hc => h c (Or.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

theorem condsAt_cons {env : ℕ → ℝ} {t : ℝ} {c : Cond} {b : List Cond} :
    CondsAt env t (c :: b) ↔ c.Holds env t ∧ CondsAt env t b := by
  simp only [CondsAt, List.mem_cons, forall_eq_or_imp]

theorem condsAt_nil {env : ℕ → ℝ} {t : ℝ} : CondsAt env t [] := fun _ h => by simp at h

/-- The floor of a function continuous at `t` with a non-integer value is constant near `t`. -/
theorem floor_eventually {f : ℝ → ℝ} {t : ℝ} (hf : ContinuousAt f t) (h : ∀ n : ℤ, f t ≠ n) :
    (fun s => (Int.floor (f s) : ℝ)) =ᶠ[nhds t] fun _ => (Int.floor (f t) : ℝ) := by
  have h1 : (Int.floor (f t) : ℝ) < f t := lt_of_le_of_ne (Int.floor_le _) (fun e => h _ e.symm)
  have h2 : f t < Int.floor (f t) + 1 := Int.lt_floor_add_one _
  have hI : Set.Ioo (Int.floor (f t) : ℝ) (Int.floor (f t) + 1) ∈ nhds (f t) := Ioo_mem_nhds h1 h2
  filter_upwards [hf.preimage_mem_nhds hI] with s hs
  obtain ⟨hs1, hs2⟩ := hs
  congr 1
  rw [Int.floor_eq_iff]
  exact ⟨hs1.le, by exact_mod_cast hs2⟩

theorem derivD_hasDerivAt' (env : ℕ → ℝ) (t : ℝ) : ∀ (a : DExpr), CondsAt env t (defCond a) →
    HasDerivAt (fun s => a.val env s) ((derivD a).val env t) t := by
  intro a
  induction a with
  | x => intro _; simpa [derivD, DExpr.val] using hasDerivAt_id' t
  | param i => intro _; simpa [derivD, DExpr.val] using hasDerivAt_const t (env i)
  | rat q => intro _; simpa [derivD, DExpr.val] using hasDerivAt_const t (q : ℝ)
  | pi => intro _; simpa [derivD, DExpr.val] using hasDerivAt_const t Real.pi
  | algRoot P k => intro _; simpa [derivD, DExpr.val] using hasDerivAt_const t ((realRoots P).getD k 0)
  | add a b iha ihb =>
    intro h; rw [defCond, condsAt_append] at h
    simpa [derivD, DExpr.val] using (iha h.1).fun_add (ihb h.2)
  | mul a b iha ihb =>
    intro h; rw [defCond, condsAt_append] at h
    have hab := (iha h.1).fun_mul (ihb h.2)
    cases a with
    | rat c => simpa [derivD, DExpr.val] using hab
    | _ => simpa [derivD, DExpr.val] using hab
  | neg a ih => intro h; simpa [derivD, DExpr.val] using (ih h).fun_neg
  | inv a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have := (ih h.2).fun_inv h.1
    simp only [derivD, DExpr.val]
    convert this using 1
    simp [div_eq_mul_inv]
  | zpow a k ih =>
    intro h; rw [defCond, condsAt_append] at h
    by_cases hk : k = 0
    · subst hk; simpa [derivD, DExpr.val] using hasDerivAt_const t (1 : ℝ)
    · have hz : a.val env t ≠ 0 ∨ 0 ≤ k := by
        by_cases hk0 : k < 0
        · left; exact h.1 (.ne0 a) (by simp [hk0])
        · right; omega
      have := (hasDerivAt_zpow k (a.val env t) hz).comp t (ih h.2)
      simp only [derivD, hk, ↓reduceIte, DExpr.val]
      refine this.congr_deriv ?_
      push_cast; ring
  | rpow a q ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have hp : 0 < a.val env t := h.1
    have := (ih h.2).rpow_const (p := (q : ℝ)) (Or.inl hp.ne')
    simp only [derivD, DExpr.val, Real.rpow_eq_pow]
    convert this using 1
    push_cast; ring
  | exp a ih => intro h; simpa [derivD, DExpr.val, mul_comm] using (ih h).exp
  | log a ih =>
    intro h
    by_cases hab : ∃ b, a = .abs b
    · obtain ⟨b, rfl⟩ := hab
      simp only [defCond, condsAt_cons] at h
      have hb : b.val env t ≠ 0 := h.2.1
      have hab' : |b.val env t| ≠ 0 := abs_ne_zero.mpr hb
      have := (ih (by simp only [defCond, condsAt_cons]; exact h.2)).log hab'
      simp only [derivD, DExpr.val] at this ⊢
      convert this using 1
      rcases lt_or_gt_of_ne hb with hn | hp
      · simp only [abs_of_neg hn]; field_simp
      · simp only [abs_of_pos hp]; field_simp
    · have hd : derivD (.log a) = .mul (derivD a) (.inv a) := by
        cases a <;> first | rfl | exact absurd ⟨_, rfl⟩ hab
      rw [hd]
      rw [defCond, condsAt_cons] at h
      have := (ih h.2).log (ne_of_gt h.1)
      simp only [DExpr.val]
      convert this using 1
      simp [div_eq_mul_inv]
  | abs a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have ha : a.val env t ≠ 0 := h.1
    have := (hasDerivAt_abs ha).comp t (ih h.2)
    simp only [derivD, DExpr.val]
    refine this.congr_deriv ?_
    rcases lt_or_gt_of_ne ha with hn | hp
    · rw [sign_neg hn, abs_of_neg hn]; field_simp; simp
    · rw [sign_pos hp, abs_of_pos hp]; field_simp; simp
  | sin a ih => intro h; simpa [derivD, DExpr.val, mul_comm] using (ih h).sin
  | cos a ih => intro h; simpa [derivD, DExpr.val, mul_comm] using (ih h).cos
  | tan a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have hc : Real.cos (a.val env t) ≠ 0 := h.1
    have := ((ih h.2).sin).fun_div ((ih h.2).cos) hc
    simp only [derivD, DExpr.val]
    convert this using 1
    have := Real.sin_sq_add_cos_sq (a.val env t)
    field_simp
    linear_combination (-(derivD a).val env t) * this
  | cot a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have hs : Real.sin (a.val env t) ≠ 0 := h.1
    have := ((ih h.2).cos).fun_div ((ih h.2).sin) hs
    simp only [derivD, DExpr.val]
    convert this using 1
    have := Real.sin_sq_add_cos_sq (a.val env t)
    simp; field_simp; linear_combination ((derivD a).val env t) * this
  | sec a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have hc : Real.cos (a.val env t) ≠ 0 := h.1
    have := ((ih h.2).cos).fun_inv hc
    simp only [derivD, DExpr.val]
    convert this using 1
    field_simp
  | csc a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have hs : Real.sin (a.val env t) ≠ 0 := h.1
    have := ((ih h.2).sin).fun_inv hs
    simp only [derivD, DExpr.val]
    convert this using 1
    field_simp
  | sinh a ih => intro h; simpa [derivD, DExpr.val, mul_comm] using (ih h).sinh
  | cosh a ih => intro h; simpa [derivD, DExpr.val, mul_comm] using (ih h).cosh
  | tanh a ih =>
    intro h
    have hc : Real.cosh (a.val env t) ≠ 0 := (Real.cosh_pos _).ne'
    have := ((ih h).sinh).fun_div ((ih h).cosh) hc
    simp only [derivD, DExpr.val, Real.tanh_eq_sinh_div_cosh]
    convert this using 1
    have := Real.cosh_sq (a.val env t)
    simp [zpow_ofNat]; field_simp; linear_combination (-(derivD a).val env t) * this
  | coth a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have ha : a.val env t ≠ 0 := h.1
    have hs : Real.sinh (a.val env t) ≠ 0 := by rwa [Ne, Real.sinh_eq_zero]
    have hc : Real.cosh (a.val env t) ≠ 0 := (Real.cosh_pos _).ne'
    have := ((ih h.2).cosh).fun_div ((ih h.2).sinh) hs
    simp only [derivD, DExpr.val, Real.tanh_eq_sinh_div_cosh, inv_div]
    convert this using 1
    have := Real.cosh_sq (a.val env t)
    simp [zpow_ofNat]; field_simp; linear_combination ((derivD a).val env t) * this
  | sech a ih =>
    intro h
    have hc : Real.cosh (a.val env t) ≠ 0 := (Real.cosh_pos _).ne'
    have := ((ih h).cosh).fun_inv hc
    simp only [derivD, DExpr.val, Real.tanh_eq_sinh_div_cosh]
    convert this using 1
    field_simp
  | csch a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have ha : a.val env t ≠ 0 := h.1
    have hs : Real.sinh (a.val env t) ≠ 0 := by rwa [Ne, Real.sinh_eq_zero]
    have := ((ih h.2).sinh).fun_inv hs
    simp only [derivD, DExpr.val, Real.tanh_eq_sinh_div_cosh, inv_div]
    convert this using 1
    field_simp
  | arctan a ih =>
    intro h
    have := (ih h).arctan
    simp only [derivD, DExpr.val]
    convert this using 1
    simp [div_eq_mul_inv, mul_comm]
  | arcsin a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have h1 : |a.val env t| < 1 := h.1
    have hm : a.val env t ≠ -1 := by intro e; rw [e] at h1; norm_num at h1
    have hp : a.val env t ≠ 1 := by intro e; rw [e] at h1; norm_num at h1
    have := (Real.hasDerivAt_arcsin hm hp).comp t (ih h.2)
    simp only [derivD, DExpr.val]
    refine this.congr_deriv ?_
    rw [Real.sqrt_eq_rpow]
    push_cast; simp [div_eq_mul_inv, mul_comm, Real.rpow_eq_pow, sub_eq_add_neg]
  | arccos a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have h1 : |a.val env t| < 1 := h.1
    have hm : a.val env t ≠ -1 := by intro e; rw [e] at h1; norm_num at h1
    have hp : a.val env t ≠ 1 := by intro e; rw [e] at h1; norm_num at h1
    have := (Real.hasDerivAt_arccos hm hp).comp t (ih h.2)
    simp only [derivD, DExpr.val]
    refine this.congr_deriv ?_
    rw [Real.sqrt_eq_rpow]
    push_cast; simp [div_eq_mul_inv, mul_comm, Real.rpow_eq_pow, sub_eq_add_neg]
  | y => intro h; rw [defCond, condsAt_cons] at h; exact absurd h.1 (by simp [Cond.Holds, DExpr.val])
  | floor a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have hc := (ih h.2).continuousAt
    simpa [derivD, DExpr.val] using (hasDerivAt_const t ((Int.floor (a.val env t) : ℤ) : ℝ)).congr_of_eventuallyEq
      (floor_eventually hc h.1)


section S2
open Risch.Trig Risch.Trig.T0 Risch.G0K Polynomial

/-! ## Evaluation of `ℚ(i)(E)` at a point, where the denominator does not vanish -/

section Ev
variable (z : ℂ)

/-- Good at `z`: the reduced denominator does not vanish there. -/
def GoodAt (x : RatFunc QI) : Prop := x.denom.eval₂ σI z ≠ 0

theorem good_of_dvd {x : RatFunc QI} {p : QI[X]} (hd : x.denom ∣ p) (hp : p.eval₂ σI z ≠ 0) : GoodAt z x := by
  obtain ⟨c, rfl⟩ := hd
  intro h; apply hp; rw [eval₂_mul, h, zero_mul]

theorem good_add {x y : RatFunc QI} (hx : GoodAt z x) (hy : GoodAt z y) :
    GoodAt z (x + y) ∧ RatFunc.eval σI z (x + y) = RatFunc.eval σI z x + RatFunc.eval σI z y :=
  ⟨good_of_dvd z (RatFunc.denom_add_dvd x y) (by rw [eval₂_mul]; exact mul_ne_zero hx hy),
    RatFunc.eval_add σI z hx hy⟩

theorem good_mul {x y : RatFunc QI} (hx : GoodAt z x) (hy : GoodAt z y) :
    GoodAt z (x * y) ∧ RatFunc.eval σI z (x * y) = RatFunc.eval σI z x * RatFunc.eval σI z y :=
  ⟨good_of_dvd z (RatFunc.denom_mul_dvd x y) (by rw [eval₂_mul]; exact mul_ne_zero hx hy),
    RatFunc.eval_mul σI z hx hy⟩

theorem good_neg {x : RatFunc QI} (hx : GoodAt z x) :
    GoodAt z (-x) ∧ RatFunc.eval σI z (-x) = -RatFunc.eval σI z x := by
  have h1 : GoodAt z (RatFunc.C (-1)) := by
    show (RatFunc.C (-1 : QI)).denom.eval₂ σI z ≠ 0
    rw [RatFunc.denom_C]; simp
  obtain ⟨g, e⟩ := good_mul z h1 hx
  rw [show RatFunc.C (-1 : QI) * x = -x by rw [map_neg, map_one]; ring] at g e
  exact ⟨g, by rw [e, RatFunc.eval_C]; simp⟩

theorem good_C (c : QI) : GoodAt z (RatFunc.C c) ∧ RatFunc.eval σI z (RatFunc.C c) = σI c := by
  simp [GoodAt, RatFunc.denom_C, RatFunc.eval_C]

theorem good_inv {x : RatFunc QI} (hx : GoodAt z x) (h0 : RatFunc.eval σI z x ≠ 0) :
    GoodAt z x⁻¹ ∧ RatFunc.eval σI z x⁻¹ = (RatFunc.eval σI z x)⁻¹ := by
  have hn : x.num.eval₂ σI z ≠ 0 := by
    intro h; apply h0; change x.num.eval₂ σI z / x.denom.eval₂ σI z = 0; rw [h, zero_div]
  have hxi : x⁻¹ = algebraMap QI[X] (RatFunc QI) x.denom / algebraMap QI[X] (RatFunc QI) x.num := by
    conv_lhs => rw [← RatFunc.num_div_denom x]
    rw [inv_div]
  have hg : GoodAt z x⁻¹ := good_of_dvd z (by rw [hxi]; exact RatFunc.denom_div_dvd _ _) hn
  refine ⟨hg, ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact h0 (RatFunc.eval_zero σI z)
  have := (good_mul z hx hg).2
  rw [mul_inv_cancel₀ hx0, RatFunc.eval_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem good_pow {x : RatFunc QI} (hx : GoodAt z x) : ∀ n : ℕ,
    GoodAt z (x ^ n) ∧ RatFunc.eval σI z (x ^ n) = RatFunc.eval σI z x ^ n := by
  intro n
  induction n with
  | zero => simpa using (good_C z 1)
  | succ n ih =>
    obtain ⟨g, e⟩ := good_mul z ih.1 hx
    rw [← pow_succ] at g e
    exact ⟨g, by rw [e, ih.2, pow_succ]⟩

theorem good_zpow {x : RatFunc QI} (hx : GoodAt z x) (k : ℤ) (hk : k < 0 → RatFunc.eval σI z x ≠ 0) :
    GoodAt z (x ^ k) ∧ RatFunc.eval σI z (x ^ k) = RatFunc.eval σI z x ^ k := by
  rcases le_or_gt 0 k with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simpa using good_pow z hx n
  · obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat h.le
    subst hn
    have hp := good_pow z hx n
    have h0 : RatFunc.eval σI z (x ^ n) ≠ 0 := by rw [hp.2]; exact pow_ne_zero _ (hk h)
    obtain ⟨g, e⟩ := good_inv z hp.1 h0
    refine ⟨by simpa [zpow_neg] using g, ?_⟩
    simp only [zpow_neg, zpow_natCast]; rw [e, hp.2]

theorem good_X (hz : z ≠ 0) (k : ℤ) :
    GoodAt z (RatFunc.X ^ k) ∧ RatFunc.eval σI z (RatFunc.X ^ k) = z ^ k := by
  have hX : GoodAt z RatFunc.X := by simp [GoodAt, RatFunc.denom_X]
  have e : RatFunc.eval σI z RatFunc.X = z := RatFunc.eval_X σI z
  have := good_zpow z hX k (fun _ => by rw [e]; exact hz)
  rwa [e] at this

end Ev

/-! ## `evalE` is `RatFunc.eval` -/

theorem evalE_eq (q t : ℝ) (v : LvlK QI 0) :
    evalE q t v = RatFunc.eval σI (Complex.exp (Complex.I * (q * t))) (toRK v) := by
  obtain ⟨hn, hd⟩ := toRK_num_denom v
  simp only [evalE, RatFunc.eval, hn, hd]

/-! ## The leaves -/

theorem linX_sound (env : ℕ → ℝ) (t : ℝ) (a : DExpr) : ∀ r : ℚ, linX a = some r → a.val env t = r * t := by
  induction a using linX.induct with
  | case1 => intro r h; simp [linX] at h; subst h; simp [DExpr.val]
  | case2 c a ih =>
    intro r h; simp only [linX] at h
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [DExpr.val, ih r' hr']; push_cast; ring
  | case3 a c _ ih =>
    intro r h; simp only [linX] at h
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [DExpr.val, ih r' hr']; push_cast; ring
  | case4 a ih =>
    intro r h; simp only [linX] at h
    obtain ⟨r', hr', rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [DExpr.val, ih r' hr']; push_cast; ring
  | case5 a b iha ihb =>
    intro r h; simp only [linX] at h
    rcases ha : linX a with _ | ra <;> rcases hb : linX b with _ | rb <;> simp [ha, hb] at h
    subst h; simp only [DExpr.val, iha ra ha, ihb rb hb]; push_cast; ring
  | case6 a _ _ _ _ _ =>
    intro r h; rw [linX] at h <;> simp_all

theorem σI_ι : σI ι = Complex.I := by simp [σI, QF.liftF, ι, QF.ω]
theorem σI_rat (c : ℚ) : σI (c : QI) = (c : ℂ) := map_ratCast σI c

section Leaves
variable {q r : ℚ} (hq : q ≠ 0) (hr : okMult q r = true) (t : ℝ)
include hq hr

theorem okMult_spec : r = (r / q).num * q := by
  simp only [okMult, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hr
  have h := Rat.den_eq_one_iff (r / q) |>.mp hr.2
  rw [h]; field_simp

theorem exp_pow_k : Complex.exp (Complex.I * (q * t)) ^ (r / q).num = Complex.exp (Complex.I * (r * t)) := by
  rw [← Complex.exp_int_mul]; congr 1
  conv_rhs => rw [okMult_spec hq hr]
  push_cast; ring

theorem good_sinE :
    GoodAt (Complex.exp (Complex.I * (q * t))) (toRK (sinE q r)) ∧
      RatFunc.eval σI (Complex.exp (Complex.I * (q * t))) (toRK (sinE q r)) = (Real.sin (r * t) : ℂ) := by
  set z := Complex.exp (Complex.I * (q * t))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have e : toRK (sinE q r) = (RatFunc.X ^ (r / q).num - RatFunc.X ^ (-(r / q).num)) *
      (RatFunc.C 2 * RatFunc.C ι)⁻¹ := by
    simp [sinE, map_sub, map_mul, map_inv₀, map_zpow₀, toRK_x, toRK_const, map_ofNat]
  rw [e]
  obtain ⟨g1, e1⟩ := good_X z hz (r / q).num
  obtain ⟨g2, e2⟩ := good_X z hz (-(r / q).num)
  obtain ⟨g3, e3⟩ := good_neg z g2
  obtain ⟨g4, e4⟩ := good_add z g1 g3
  obtain ⟨gc, ec⟩ := good_mul z (good_C z 2).1 (good_C z ι).1
  have hc0 : RatFunc.eval σI z (RatFunc.C 2 * RatFunc.C ι) ≠ 0 := by
    rw [ec, (good_C z 2).2, (good_C z ι).2, σI_ι]; simp
  obtain ⟨g5, e5⟩ := good_inv z gc hc0
  rw [sub_eq_add_neg]
  obtain ⟨g6, e6⟩ := good_mul z g4 g5
  refine ⟨g6, ?_⟩
  rw [e6, e4, e3, e1, e2, e5, ec, (good_C z 2).2, (good_C z ι).2, σI_ι, zpow_neg, exp_pow_k hq hr t,
    Complex.ofReal_sin, Complex.sin]
  push_cast
  rw [← Complex.exp_neg]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  simp [map_ofNat]
  ring

theorem good_cosE :
    GoodAt (Complex.exp (Complex.I * (q * t))) (toRK (cosE q r)) ∧
      RatFunc.eval σI (Complex.exp (Complex.I * (q * t))) (toRK (cosE q r)) = (Real.cos (r * t) : ℂ) := by
  set z := Complex.exp (Complex.I * (q * t))
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have e : toRK (cosE q r) = (RatFunc.X ^ (r / q).num + RatFunc.X ^ (-(r / q).num)) *
      RatFunc.C (((1 / 2 : ℚ)) : QI) := by
    simp [cosE, map_add, map_mul, map_zpow₀, toRK_x, toRK_const]
  rw [e]
  obtain ⟨g1, e1⟩ := good_X z hz (r / q).num
  obtain ⟨g2, e2⟩ := good_X z hz (-(r / q).num)
  obtain ⟨g4, e4⟩ := good_add z g1 g2
  obtain ⟨g6, e6⟩ := good_mul z g4 (good_C z _).1
  refine ⟨g6, ?_⟩
  rw [e6, e4, e1, e2, (good_C z _).2, σI_rat, zpow_neg, exp_pow_k hq hr t, Complex.ofReal_cos, Complex.cos]
  push_cast
  rw [← Complex.exp_neg]
  ring_nf

end Leaves

/-- **D-S2T, with the denominator.** -/
theorem encT_good (env : ℕ → ℝ) {q : ℚ} (hq : q ≠ 0) (t : ℝ) :
    ∀ (a : DExpr) (v : LvlK QI 0), encT q a = some v → CondsAt env t (defCond a) →
      GoodAt (Complex.exp (Complex.I * (q * t))) (toRK v) ∧
        RatFunc.eval σI (Complex.exp (Complex.I * (q * t))) (toRK v) = (a.val env t : ℂ) := by
  set z := Complex.exp (Complex.I * (q * t))
  intro a
  induction a with
  | rat c =>
    intro v h _; simp only [encT, Option.some.injEq] at h; subst h
    rw [toRK_const]; exact ⟨(good_C z _).1, by rw [(good_C z _).2, σI_rat]; simp [DExpr.val]⟩
  | add a b iha ihb =>
    intro v h hd; simp only [defCond, CondsAt, List.mem_append] at hd
    simp only [encT] at h
    rcases ha : encT q a with _ | u <;> rcases hb : encT q b with _ | w <;> simp [ha, hb] at h
    subst h
    obtain ⟨g1, e1⟩ := iha u ha (fun c hc => hd c (Or.inl hc))
    obtain ⟨g2, e2⟩ := ihb w hb (fun c hc => hd c (Or.inr hc))
    rw [map_add]; obtain ⟨g, e⟩ := good_add z g1 g2
    exact ⟨g, by rw [e, e1, e2]; simp [DExpr.val]⟩
  | mul a b iha ihb =>
    intro v h hd; simp only [defCond, CondsAt, List.mem_append] at hd
    simp only [encT] at h
    rcases ha : encT q a with _ | u <;> rcases hb : encT q b with _ | w <;> simp [ha, hb] at h
    subst h
    obtain ⟨g1, e1⟩ := iha u ha (fun c hc => hd c (Or.inl hc))
    obtain ⟨g2, e2⟩ := ihb w hb (fun c hc => hd c (Or.inr hc))
    rw [map_mul]; obtain ⟨g, e⟩ := good_mul z g1 g2
    exact ⟨g, by rw [e, e1, e2]; simp [DExpr.val]⟩
  | neg a ih =>
    intro v h hd; simp only [encT] at h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, e1⟩ := ih u hu hd
    rw [map_neg]; obtain ⟨g, e⟩ := good_neg z g1
    exact ⟨g, by rw [e, e1]; simp [DExpr.val]⟩
  | inv a ih =>
    intro v h hd; simp only [defCond, CondsAt, List.mem_cons, forall_eq_or_imp] at hd
    simp only [encT] at h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, e1⟩ := ih u hu hd.2
    have h0 : RatFunc.eval σI z (toRK u) ≠ 0 := by rw [e1]; exact_mod_cast hd.1
    rw [map_inv₀]; obtain ⟨g, e⟩ := good_inv z g1 h0
    exact ⟨g, by rw [e, e1]; simp [DExpr.val]⟩
  | zpow a k ih =>
    intro v h hd; simp only [defCond, CondsAt, List.mem_append] at hd
    simp only [encT] at h
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨g1, e1⟩ := ih u hu (fun c hc => hd c (Or.inr hc))
    have hk : k < 0 → RatFunc.eval σI z (toRK u) ≠ 0 := fun hk => by
      rw [e1]; exact_mod_cast hd (.ne0 a) (Or.inl (by simp [hk]))
    rw [map_zpow₀]; obtain ⟨g, e⟩ := good_zpow z g1 k hk
    exact ⟨g, by rw [e, e1]; simp [DExpr.val]⟩
  | sin a _ =>
    intro v h hd; simp only [encT] at h
    rcases hl : linX a with _ | r <;> simp [hl] at h
    obtain ⟨hok, rfl⟩ := h
    simpa [DExpr.val, linX_sound env t a r hl] using good_sinE hq hok t
  | cos a _ =>
    intro v h hd; simp only [encT] at h
    rcases hl : linX a with _ | r <;> simp [hl] at h
    obtain ⟨hok, rfl⟩ := h
    simpa [DExpr.val, linX_sound env t a r hl] using good_cosE hq hok t
  | tan a _ =>
    intro v h hd; simp only [defCond, CondsAt, List.mem_cons, forall_eq_or_imp] at hd
    simp only [encT] at h
    rcases hl : linX a with _ | r <;> simp [hl] at h
    obtain ⟨hok, rfl⟩ := h
    have hc : Real.cos (r * t) ≠ 0 := by have := hd.1; simp only [Cond.Holds, linX_sound env t a r hl] at this; exact this
    obtain ⟨gs, es⟩ := good_sinE hq hok t
    obtain ⟨gc, ec⟩ := good_cosE hq hok t
    have h0 : RatFunc.eval σI z (toRK (cosE q r)) ≠ 0 := by rw [ec]; exact_mod_cast hc
    obtain ⟨gi, ei⟩ := good_inv z gc h0
    rw [map_mul, map_inv₀]; obtain ⟨g, e⟩ := good_mul z gs gi
    exact ⟨g, by rw [e, es, ei, ec]; simp [DExpr.val, linX_sound env t a r hl, div_eq_mul_inv]⟩
  | cot a _ =>
    intro v h hd; simp only [defCond, CondsAt, List.mem_cons, forall_eq_or_imp] at hd
    simp only [encT] at h
    rcases hl : linX a with _ | r <;> simp [hl] at h
    obtain ⟨hok, rfl⟩ := h
    have hs : Real.sin (r * t) ≠ 0 := by have := hd.1; simp only [Cond.Holds, linX_sound env t a r hl] at this; exact this
    obtain ⟨gs, es⟩ := good_sinE hq hok t
    obtain ⟨gc, ec⟩ := good_cosE hq hok t
    have h0 : RatFunc.eval σI z (toRK (sinE q r)) ≠ 0 := by rw [es]; exact_mod_cast hs
    obtain ⟨gi, ei⟩ := good_inv z gs h0
    rw [map_mul, map_inv₀]; obtain ⟨g, e⟩ := good_mul z gc gi
    exact ⟨g, by rw [e, ec, ei, es]; simp [DExpr.val, linX_sound env t a r hl, div_eq_mul_inv]⟩
  | sec a _ =>
    intro v h hd; simp only [defCond, CondsAt, List.mem_cons, forall_eq_or_imp] at hd
    simp only [encT] at h
    rcases hl : linX a with _ | r <;> simp [hl] at h
    obtain ⟨hok, rfl⟩ := h
    have hc : Real.cos (r * t) ≠ 0 := by have := hd.1; simp only [Cond.Holds, linX_sound env t a r hl] at this; exact this
    obtain ⟨gc, ec⟩ := good_cosE hq hok t
    have h0 : RatFunc.eval σI z (toRK (cosE q r)) ≠ 0 := by rw [ec]; exact_mod_cast hc
    rw [map_inv₀]; obtain ⟨g, e⟩ := good_inv z gc h0
    exact ⟨g, by rw [e, ec]; simp [DExpr.val, linX_sound env t a r hl]⟩
  | csc a _ =>
    intro v h hd; simp only [defCond, CondsAt, List.mem_cons, forall_eq_or_imp] at hd
    simp only [encT] at h
    rcases hl : linX a with _ | r <;> simp [hl] at h
    obtain ⟨hok, rfl⟩ := h
    have hs : Real.sin (r * t) ≠ 0 := by have := hd.1; simp only [Cond.Holds, linX_sound env t a r hl] at this; exact this
    obtain ⟨gs, es⟩ := good_sinE hq hok t
    have h0 : RatFunc.eval σI z (toRK (sinE q r)) ≠ 0 := by rw [es]; exact_mod_cast hs
    rw [map_inv₀]; obtain ⟨g, e⟩ := good_inv z gs h0
    exact ⟨g, by rw [e, es]; simp [DExpr.val, linX_sound env t a r hl]⟩
  | _ => intro v h; simp [encT] at h

theorem encT_sound' (env : ℕ → ℝ) {q : ℚ} (hq : q ≠ 0) {a : DExpr} {v : LvlK QI 0} (h : encT q a = some v) (t : ℝ)
    (hd : CondsAt env t (defCond a)) : evalE q t v = (a.val env t : ℂ) := by
  rw [evalE_eq]; exact (encT_good env hq t a v h hd).2

end S2

/-! ## D-S3T -/

theorem conds_defined (env : ℕ → ℝ) (t : ℝ) : ∀ a : DExpr, CondsAt env t (defCond a) → a.DefinedAt env t := by
  intro a
  induction a with
  | x | param _ | rat _ | pi => intro _; trivial
  | algRoot P k => intro h; exact h (.rootOK P k) (by simp [defCond])
  | add a b iha ihb | mul a b iha ihb =>
    intro h; rw [defCond, condsAt_append] at h; exact ⟨iha h.1, ihb h.2⟩
  | neg a ih | exp a ih | sin a ih | cos a ih | sinh a ih | cosh a ih | tanh a ih | sech a ih | arctan a ih =>
    intro h; exact ih h
  | inv a ih => intro h; rw [defCond, condsAt_cons] at h; exact ⟨ih h.2, h.1⟩
  | zpow a k ih =>
    intro h; rw [defCond, condsAt_append] at h
    refine ⟨ih h.2, ?_⟩
    by_cases hk : k < 0
    · right; exact h.1 (.ne0 a) (by simp [hk])
    · left; omega
  | rpow a _ ih | log a ih => intro h; rw [defCond, condsAt_cons] at h; exact ⟨ih h.2, h.1⟩
  | abs a ih => intro h; rw [defCond, condsAt_cons] at h; exact ih h.2
  | tan a ih | sec a ih | cot a ih | csc a ih | coth a ih | csch a ih | arcsin a ih | arccos a ih =>
    intro h; rw [defCond, condsAt_cons] at h; exact ⟨ih h.2, h.1⟩
  | y => intro h; rw [defCond, condsAt_cons] at h; exact absurd h.1 (by simp [Cond.Holds, DExpr.val])
  | floor a ih => intro h; rw [defCond, condsAt_cons] at h; exact ih h.2

theorem derivD_conds (env : ℕ → ℝ) (t : ℝ) : ∀ a : DExpr, CondsAt env t (defCond a) →
    CondsAt env t (defCond (derivD a)) := by
  intro a
  induction a with
  | x | param _ | rat _ | pi | algRoot _ _ | floor _ _ => intro _; simp [derivD, defCond, condsAt_nil]
  | add a b iha ihb =>
    intro h; rw [defCond, condsAt_append] at h
    simp only [derivD, defCond, condsAt_append]; exact ⟨iha h.1, ihb h.2⟩
  | mul a b iha ihb =>
    intro h; rw [defCond, condsAt_append] at h
    by_cases hc : ∃ c, a = .rat c
    · obtain ⟨c, rfl⟩ := hc
      simp only [derivD, defCond, condsAt_append, condsAt_nil, true_and]; exact ihb h.2
    · have hd : derivD (.mul a b) = .add (.mul (derivD a) b) (.mul a (derivD b)) := by
        cases a <;> first | rfl | exact absurd ⟨_, rfl⟩ hc
      rw [hd]; simp only [defCond, condsAt_append]; exact ⟨⟨iha h.1, h.2⟩, h.1, ihb h.2⟩
  | neg a ih => intro h; exact ih h
  | inv a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    refine ⟨ih h.2, ⟨?_, ?_, h.2⟩⟩
    · show (DExpr.zpow a 2).val env t ≠ 0
      simp only [DExpr.val]; exact zpow_ne_zero _ h.1
    · exact fun c hc => by simp at hc
  | zpow a k ih =>
    intro h; rw [defCond, condsAt_append] at h
    by_cases hk : k = 0
    · simp [derivD, hk, defCond, condsAt_nil]
    · simp only [derivD, hk, ↓reduceIte, defCond, condsAt_append, condsAt_nil, true_and]
      refine ⟨⟨?_, h.2⟩, ih h.2⟩
      intro c hc
      split_ifs at hc with hk1
      · simp at hc; subst hc
        exact h.1 (.ne0 a) (by simp; omega)
      · simp at hc
  | rpow a q ih =>
    intro h; rw [defCond, condsAt_cons] at h
    simp only [derivD, defCond, condsAt_append, condsAt_cons, condsAt_nil, true_and]
    exact ⟨⟨h.1, h.2⟩, ih h.2⟩
  | exp a ih =>
    intro h; simp only [derivD, defCond, condsAt_append]; exact ⟨h, ih h⟩
  | log a ih =>
    intro h
    by_cases hab : ∃ b, a = .abs b
    · obtain ⟨b, rfl⟩ := hab
      simp only [defCond, condsAt_cons] at h
      have ihb := ih (by simp only [defCond, condsAt_cons]; exact h.2)
      simp only [derivD, defCond, condsAt_append, condsAt_cons] at ihb ⊢
      exact ⟨ihb.2, h.2.1, h.2.2⟩
    · have hd : derivD (.log a) = .mul (derivD a) (.inv a) := by
        cases a <;> first | rfl | exact absurd ⟨_, rfl⟩ hab
      rw [hd]; rw [defCond, condsAt_cons] at h
      simp only [defCond, condsAt_append, condsAt_cons]
      exact ⟨ih h.2, (ne_of_gt h.1), h.2⟩
  | abs a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have ha : Cond.Holds env t (.ne0 (.abs a)) := by
      show |a.val env t| ≠ 0; exact abs_ne_zero.mpr h.1
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    exact ⟨⟨h.2, ha, h.1, h.2⟩, ih h.2⟩
  | sin a ih => intro h; simp only [derivD, defCond, condsAt_append]; exact ⟨h, ih h⟩
  | cos a ih => intro h; simp only [derivD, defCond, condsAt_append]; exact ⟨h, ih h⟩
  | sinh a ih => intro h; simp only [derivD, defCond, condsAt_append]; exact ⟨h, ih h⟩
  | cosh a ih => intro h; simp only [derivD, defCond, condsAt_append]; exact ⟨h, ih h⟩
  | tanh a ih =>
    intro h; simp only [derivD, defCond, condsAt_append]
    exact ⟨⟨by simp [condsAt_nil], h⟩, ih h⟩
  | sech a ih =>
    intro h; simp only [derivD, defCond, condsAt_append]; exact ⟨⟨h, h⟩, ih h⟩
  | tan a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    exact ⟨⟨by simp [condsAt_nil], h.1, h.2⟩, ih h.2⟩
  | cot a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    exact ⟨⟨by simp [condsAt_nil], h.1, h.2⟩, ih h.2⟩
  | sec a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    exact ⟨⟨⟨h.1, h.2⟩, h.1, h.2⟩, ih h.2⟩
  | csc a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    exact ⟨⟨⟨h.1, h.2⟩, h.1, h.2⟩, ih h.2⟩
  | coth a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    exact ⟨⟨by simp [condsAt_nil], h.1, h.2⟩, ih h.2⟩
  | csch a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    exact ⟨⟨⟨h.1, h.2⟩, h.1, h.2⟩, ih h.2⟩
  | arctan a ih =>
    intro h
    have h1 : Cond.Holds env t (.ne0 (.add (.rat 1) (.zpow a 2))) := by
      show ((1 : ℚ) : ℝ) + a.val env t ^ (2 : ℤ) ≠ 0
      push_cast; positivity
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    exact ⟨ih h, h1, ⟨condsAt_nil, by simp [condsAt_nil], h⟩⟩
  | arcsin a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have hlt : |a.val env t| < 1 := h.1
    have hp : (0 : ℝ) < 1 + -a.val env t ^ (2 : ℤ) := by
      have : a.val env t ^ 2 < 1 := by
        have := sq_lt_one_iff_abs_lt_one (a.val env t) |>.mpr hlt; exact this
      simp only [zpow_ofNat]; linarith
    have h1 : Cond.Holds env t (.pos (.add (.rat 1) (.neg (.zpow a 2)))) := by
      show (0 : ℝ) < (1 : ℚ) + -a.val env t ^ (2 : ℤ); push_cast; exact hp
    have h2 : Cond.Holds env t (.ne0 (.rpow (.add (.rat 1) (.neg (.zpow a 2))) (1 / 2))) := by
      show Real.rpow ((1 : ℚ) + -a.val env t ^ (2 : ℤ)) ((1 / 2 : ℚ) : ℝ) ≠ 0
      push_cast; exact (Real.rpow_pos_of_pos hp _).ne'
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    exact ⟨ih h.2, h2, h1, ⟨condsAt_nil, by simp [condsAt_nil], h.2⟩⟩
  | arccos a ih =>
    intro h; rw [defCond, condsAt_cons] at h
    have hlt : |a.val env t| < 1 := h.1
    have hp : (0 : ℝ) < 1 + -a.val env t ^ (2 : ℤ) := by
      have : a.val env t ^ 2 < 1 := by
        have := sq_lt_one_iff_abs_lt_one (a.val env t) |>.mpr hlt; exact this
      simp only [zpow_ofNat]; linarith
    have h1 : Cond.Holds env t (.pos (.add (.rat 1) (.neg (.zpow a 2)))) := by
      show (0 : ℝ) < (1 : ℚ) + -a.val env t ^ (2 : ℤ); push_cast; exact hp
    have h2 : Cond.Holds env t (.ne0 (.rpow (.add (.rat 1) (.neg (.zpow a 2))) (1 / 2))) := by
      show Real.rpow ((1 : ℚ) + -a.val env t ^ (2 : ℤ)) ((1 / 2 : ℚ) : ℝ) ≠ 0
      push_cast; exact (Real.rpow_pos_of_pos hp _).ne'
    simp only [derivD, defCond, condsAt_append, condsAt_cons]
    exact ⟨ih h.2, h2, h1, ⟨condsAt_nil, by simp [condsAt_nil], h.2⟩⟩
  | y => intro _; simp only [derivD, defCond]; exact condsAt_nil

open Risch.Trig in
theorem checkT_antiderivOn' (env : ℕ → ℝ) {d : DForm} {fD : DExpr} (h : checkT d fD = true) {I : Set ℝ}
    (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD)) :
    d.AntiderivOn env (fun t => fD.val env t) I := by
  obtain ⟨m, ss⟩ := d
  simp only [checkT, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨hs, h2⟩ := h
  subst hs
  split at h2
  · exact absurd h2 (by simp)
  rename_i q hq
  have hq0 := (chooseQ_spec hq).1
  split at h2
  · rename_i u v hu hv
    have huv : u = v := by simpa using h2
    subst huv
    refine ⟨fun s hs => by simp at hs, fun t => m.val env t, ⟨fun _ _ _ => 0, fun j => j.elim0, fun t _ => by simp⟩,
      fun t ht => ⟨conds_defined env t m (hI t ht).1, ?_⟩⟩
    have hd := derivD_hasDerivAt' env t m (hI t ht).1
    have e1 := encT_sound' env hq0 hu t (derivD_conds env t m (hI t ht).1)
    have e2 := encT_sound' env hq0 hv t (hI t ht).2
    have : (derivD m).val env t = fD.val env t := by exact_mod_cast e1.symm.trans e2
    rwa [this] at hd
  · exact absurd h2 (by simp)

end Proofs

/-! ## Statements -/

/-- **D-S1.** Where every condition of `a` holds, `a` is differentiable with derivative `derivD a`. -/
theorem derivD_hasDerivAt (env : ℕ → ℝ) (t : ℝ) (a : DExpr) (h : CondsAt env t (defCond a)) :
    HasDerivAt (fun s => a.val env s) ((derivD a).val env t) t :=
  derivD_hasDerivAt' env t a h

/-- **D-S2T.** Where every condition of `a` holds, its encoding's value at `E = e^{iqt}` is `a`'s value. -/
theorem encT_sound (env : ℕ → ℝ) {q : ℚ} (hq : q ≠ 0) {a : DExpr} {v : LvlK QI 0} (h : encT q a = some v) (t : ℝ)
    (hd : CondsAt env t (defCond a)) : evalE q t v = (a.val env t : ℂ) :=
  encT_sound' env hq h t hd

/-- **D-S3T, the reading.** If the trig check passes, the display is an antiderivative of the integrand on every set
where the conditions of the display and of the integrand hold. -/
theorem checkT_antiderivOn (env : ℕ → ℝ) {d : DForm} {fD : DExpr} (h : checkT d fD = true) {I : Set ℝ}
    (hI : ∀ t ∈ I, CondsAt env t (defCond d.main) ∧ CondsAt env t (defCond fD)) :
    d.AntiderivOn env (fun t => fD.val env t) I :=
  checkT_antiderivOn' env h hI

end Risch.Display
