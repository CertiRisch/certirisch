import Risch.Trig.Run3
import Risch.Trig.TransferLemmas
import Risch.Const.Biquadratic
import Risch.G0K.Param
import Risch.G0.Subst
import Risch.S2b.MirrorSim
import Risch.G0.Param
import Risch.Build.Totality
import Risch.Build.Reports
import Risch.Build.Rep
import Risch.Build.EndToEnd
import Risch.Exp.Spec.BaseLevelSpec
import Risch.QLog.Headline

/-!
# ADR 0075 T0: the trig route always answers on real rational functions of `sin` and `cos` (draft, not yet frozen)

The class: rational functions with rational coefficients of `sin(r·x)` and `cos(r·x)` (`r` rational, nonzero; `tan`,
`cot`, `sec`, `csc` as quotients), with no division by an expression that is identically zero, and at least one
`sin` or `cos`. On it, `routeTrig3` answers `integral`, for every choice of producers (they play no part: there is
no radical).

Definitions for sign-off: D-T0 `T0Expr`, `T0Expr.toK` (the tool's encoding, `sin a = (e^{ia} − e^{−ia})/(2i)`,
`cos a = (e^{ia} + e^{−ia})/2`), `T0Expr.rs`, `T0Expr.invArgs`, D-IS `InScopeT0` (decidable), D-SN `sentenceT0`.
Statements for sign-off: T0-S `routeTrig3_complete_T0`, T0-D `inScopeT0_decidable` (an instance), T0-N
(non-vacuity: concrete members), T0-L (the tool's lowering agrees with `toK`, a test at the build).
-/

namespace Risch.Trig.T0

open Risch Risch.Build Risch.M2I Risch.Trig Risch.Route
open scoped Differential

/-! ## D-T0. The class's syntax -/

/-- **D-T0.** Rational expressions in `sin(r·x)` and `cos(r·x)` with rational coefficients. -/
inductive T0Expr where
  | rat (q : ℚ)
  | sin (r : ℚ)
  | cos (r : ℚ)
  | tan (r : ℚ)
  | cot (r : ℚ)
  | sec (r : ℚ)
  | csc (r : ℚ)
  | add (a b : T0Expr)
  | mul (a b : T0Expr)
  | neg (a : T0Expr)
  | inv (a : T0Expr)
  | zpow (a : T0Expr) (k : ℤ)
  deriving DecidableEq, Repr

namespace T0Expr

/-- `i·r·x`, the argument of the exponentials. -/
def argK (r : ℚ) : ExprK QI := .mul (.cst ι) (.mul (.cst (r : QI)) .x)

/-- `sin(r·x)` over `ℚ(i)`: `(e^{irx} − e^{−irx})/(2i)` (`Tool/Trig.lean`'s `sinK` at `a = r·x`). -/
def sinK (r : ℚ) : ExprK QI :=
  .mul (.add (.exp (argK r)) (.neg (.exp (.neg (argK r))))) (.inv (.mul (.cst (2 : QI)) (.cst ι)))

/-- `cos(r·x)` over `ℚ(i)`: `(e^{irx} + e^{−irx})/2` (`Tool/Trig.lean`'s `cosK` at `a = r·x`). -/
def cosK (r : ℚ) : ExprK QI := .mul (.add (.exp (argK r)) (.exp (.neg (argK r)))) (.cst ((1 / 2 : ℚ) : QI))

/-- **D-T0.** The tool's encoding over `ℚ(i)` (ADR 0070 U4, `Tool/Trig.lean`'s `lowerK`): `tan`, `cot`, `sec`, `csc`
as the quotients `lowerK` writes. -/
def toK : T0Expr → ExprK QI
  | .rat q => .cst (q : QI)
  | .sin r => sinK r
  | .cos r => cosK r
  | .tan r => .mul (sinK r) (.inv (cosK r))
  | .cot r => .mul (cosK r) (.inv (sinK r))
  | .sec r => .inv (cosK r)
  | .csc r => .inv (sinK r)
  | .add a b => .add a.toK b.toK
  | .mul a b => .mul a.toK b.toK
  | .neg a => .neg a.toK
  | .inv a => .inv a.toK
  | .zpow a k => .zpow a.toK k

/-- The multiples `r` of its `sin` and `cos`. -/
def rs : T0Expr → List ℚ
  | .rat _ => []
  | .sin r | .cos r | .tan r | .cot r | .sec r | .csc r => [r]
  | .add a b | .mul a b => a.rs ++ b.rs
  | .neg a | .inv a | .zpow a _ => a.rs

/-- The arguments of its inverses (`inv a`, `zpow a k` with `k < 0`, and the denominators `toK` writes for `tan`,
`cot`, `sec`, `csc`: `cos(rx)` or `sin(rx)`, never identically zero, but decided the same way). -/
def invArgs : T0Expr → List T0Expr
  | .rat _ | .sin _ | .cos _ => []
  | .tan r | .sec r => [.cos r]
  | .cot r | .csc r => [.sin r]
  | .add a b | .mul a b => a.invArgs ++ b.invArgs
  | .neg a => a.invArgs
  | .inv a => a :: a.invArgs
  | .zpow a k => (if k < 0 then [a] else []) ++ a.invArgs

end T0Expr

/-! ## D-IS. The scope, decidable -/

/-- No inverse of an expression that is identically zero, decided **exactly** in `ℚ(i)(u)`, `u = e^{iqx}`, `q` the trig
route's own choice: `nf` computes the normal form with exact arithmetic on reduced fractions (`Frac`, unique
representatives: `Frac.toRF_injective`), and an argument is identically zero iff its normal form is empty (T0-Z). -/
def InvsNonzero (te : T0Expr) : Prop :=
  match chooseQ (trigRs te.toK) with
  | none => True
  | some q => ∀ a ∈ te.invArgs, nf q (.cst 1) a.toK ≠ some []

/-- **D-IS.** `te` is in T0's scope: at least one trig function, every multiple nonzero, and no division by an
expression that is identically zero. -/
def InScopeT0 (te : T0Expr) : Prop :=
  te.rs ≠ [] ∧ (∀ r ∈ te.rs, r ≠ 0) ∧ InvsNonzero te

instance (te : T0Expr) : Decidable (InvsNonzero te) := by
  unfold InvsNonzero; split <;> infer_instance

instance (te : T0Expr) : Decidable (InScopeT0 te) := by
  unfold InScopeT0; infer_instance

/-- **D-SN.** The scope's sentence (main's scope test, part (2): conditions outside `InScope` are stated, none hidden). -/
def sentenceT0 : String :=
  "Every rational function with rational coefficients of sin(r·x), cos(r·x), tan(r·x), cot(r·x), sec(r·x) and " ++
  "csc(r·x), for nonzero rational r, that uses at least one of them and never divides by an expression that is " ++
  "identically zero, has an elementary antiderivative, and CertiRisch's trig route always finds one (proved in " ++
  "Lean: routeTrig3_complete_T0); some inputs can take longer than the time limit."

section Proofs

open Risch Risch.Build Risch.M2I Risch.Trig Risch.Route Risch.G0 Risch.G0K Risch.TB Risch.S2b.RadDyn
open scoped Differential

/-! ## The normal form of a T0 expression: one term `(0, c)` -/

/-- `c` as a normal form (`[]` for `0`). -/
def mono (c : LvlK QI 0) : List Term := if c = 0 then [] else [(0, c)]

theorem addSum_mono (a b : LvlK QI 0) : addSum (mono a) (mono b) = mono (a + b) := by
  by_cases hb : b = 0
  · subst hb; simp [mono, addSum]
  by_cases ha : a = 0
  · subst ha; simp [mono, addSum, addTerm, hb]
  simp only [mono, hb, ha, ↓reduceIte, addSum, List.foldl_cons, List.foldl_nil, addTerm]
  simp only [List.find?_cons, decide_true, List.filter_cons, ne_eq, not_true_eq_false, decide_false,
    Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.nil_append]
  by_cases hab : a + b = 0 <;> simp [hab]

theorem mulSum_mono (a b : LvlK QI 0) : mulSum (mono a) (mono b) = mono (a * b) := by
  by_cases ha : a = 0
  · subst ha; simp [mono, mulSum]
  by_cases hb : b = 0
  · subst hb; simp [mono, mulSum]
  simp [mono, mulSum, addTerm, ha, hb]

theorem neg_mono (a : LvlK QI 0) : (mono a).map (fun t => (t.1, -t.2)) = mono (-a) := by
  by_cases ha : a = 0 <;> simp [mono, ha]

theorem pow_mono (a : LvlK QI 0) : ∀ n : ℕ,
    (List.range n).foldl (fun acc _ => mulSum acc (mono a)) [(0, 1)] = mono (a ^ n) := by
  intro n
  induction n with
  | zero => simp [mono]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, mulSum_mono, pow_succ]

/-! ## Conjugation and `x ↦ 1/x` -/

theorem ι_mul_ι : (-ι) * (-ι) = (((-1 : ℚ)) : QI) := by
  ext <;> simp [ι, QF.ω]

/-- Complex conjugation on `ℚ(i)`. -/
noncomputable def κ : QI →+* QI := (QF.liftF (A := QI) (-ι) ι_mul_ι).toRingHom

theorem κ_ι : κ ι = -ι := by
  simp [κ, QF.liftF, ι, QF.ω]

theorem κ_rat (q : ℚ) : κ (q : QI) = q := map_ratCast κ q

theorem X_inv_not_const : ¬ ∃ c : QI, (RatFunc.X : RatFunc QI)⁻¹ = RatFunc.C c := by
  rintro ⟨c, hc⟩
  have h1 : RatFunc.X = RatFunc.C c⁻¹ := by
    rw [map_inv₀, ← hc, inv_inv]
  have := congrArg RatFunc.intDegree h1
  rw [RatFunc.intDegree_X, RatFunc.intDegree_C] at this
  exact one_ne_zero this

/-- `κ` on coefficients, read in `ℚ(i)(x)`. -/
noncomputable def κh : LvlK QI 0 →+* RatFunc QI := (ratFuncMap κ).comp toRK
/-- `x ↦ 1/x`, read in `ℚ(i)(x)`. -/
noncomputable def jh : LvlK QI 0 →+* RatFunc QI :=
  (substRF (RatFunc.X : RatFunc QI)⁻¹ X_inv_not_const).toRingHom.comp toRK

/-- **The real-symmetric elements:** `c̄(u) = c(1/u)`, i.e. real on `|u| = 1`. A subfield. -/
noncomputable def Sym : Subfield (LvlK QI 0) := κh.eqLocusField jh

theorem κh_x (k : ℤ) : κh (LvlK.x 0 ^ k) = RatFunc.X ^ k := by
  simp [κh, toRK_x, ratFuncMap_X]

theorem jh_x (k : ℤ) : jh (LvlK.x 0 ^ k) = RatFunc.X ^ (-k) := by
  simp [jh, toRK_x, substRF_X, zpow_neg]

theorem κh_const (c : QI) : κh (LvlK.const c) = RatFunc.C (κ c) := by
  simp [κh, toRK_const, ratFuncMap_C]

theorem jh_const (c : QI) : jh (LvlK.const c) = RatFunc.C c := by
  simp only [jh, RingHom.comp_apply, toRK_const, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact (substRF _ _).commutes c


/-! ## `nf` on the shapes `toK` writes -/

variable {q : ℚ} {A : ExprK QI}

theorem const_eq_zero {c : QI} : LvlK.const c = (0 : LvlK QI 0) ↔ c = 0 := map_eq_zero _

theorem nf_cst (c : QI) : nf q A (.cst c) = some (mono (LvlK.const c)) := by
  simp [nf, mono]

theorem nf_add {a b : ExprK QI} {x y : LvlK QI 0} (ha : nf q A a = some (mono x))
    (hb : nf q A b = some (mono y)) : nf q A (.add a b) = some (mono (x + y)) := by
  simp [nf, ha, hb, addSum_mono]

theorem nf_mul {a b : ExprK QI} {x y : LvlK QI 0} (ha : nf q A a = some (mono x))
    (hb : nf q A b = some (mono y)) : nf q A (.mul a b) = some (mono (x * y)) := by
  simp [nf, ha, hb, mulSum_mono]

theorem nf_neg {a : ExprK QI} {x : LvlK QI 0} (ha : nf q A a = some (mono x)) :
    nf q A (.neg a) = some (mono (-x)) := by
  simp [nf, ha, neg_mono]

theorem nf_inv {a : ExprK QI} {x : LvlK QI 0} (ha : nf q A a = some (mono x)) (hx : x ≠ 0) :
    nf q A (.inv a) = some (mono x⁻¹) := by
  simp [nf, ha, mono, hx]

theorem nf_zpow {a : ExprK QI} {x : LvlK QI 0} (ha : nf q A a = some (mono x)) (k : ℤ)
    (hk : k < 0 → x ≠ 0) : nf q A (.zpow a k) = some (mono (x ^ k)) := by
  by_cases h0 : 0 ≤ k
  · simp only [nf, ha, Option.bind_eq_bind, Option.bind_some, h0, ↓reduceIte, pow_mono]
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]; rfl
  · have hx := hk (lt_of_not_ge h0)
    simp [nf, ha, h0, mono, hx, zpow_ne_zero]

theorem x_ne_zero : (LvlK.x 0 : LvlK QI 0) ≠ 0 := by
  intro h
  have := congrArg toRK h
  rw [toRK_x, map_zero] at this
  exact RatFunc.X_ne_zero this

theorem trigNode_argK {r : ℚ} (hr : r ≠ 0) : trigNode? (.exp (T0Expr.argK r)) = some r := by
  simp [trigNode?, T0Expr.argK, linK, ι, QF.ω, hr]

theorem trigNode_negArgK {r : ℚ} (hr : r ≠ 0) : trigNode? (.exp (.neg (T0Expr.argK r))) = some (-r) := by
  simp [trigNode?, T0Expr.argK, linK, ι, QF.ω, hr]


theorem ι_ne_zero : ι ≠ 0 := by
  intro h; have := congrArg QuadraticAlgebra.im h; simp [ι, QF.ω] at this

theorem nf_exp_trig {b : ExprK QI} {r : ℚ} (h : trigNode? (.exp b) = some r) (hd : (r / q).den = 1) :
    nf q A (.exp b) = some (mono (LvlK.x 0 ^ (r / q).num)) := by
  simp [nf, h, hd, mono, x_ne_zero, zpow_ne_zero]

/-- The value of `sin(rx)` in `ℚ(i)(u)`: `(u^k − u^{−k})/(2i)`, `k = r/q`. -/
noncomputable def sinV (q r : ℚ) : LvlK QI 0 :=
  (LvlK.x 0 ^ (r / q).num - LvlK.x 0 ^ (-(r / q).num)) * (LvlK.const 2 * LvlK.const ι)⁻¹
/-- The value of `cos(rx)`: `(u^k + u^{−k})/2`. -/
noncomputable def cosV (q r : ℚ) : LvlK QI 0 :=
  (LvlK.x 0 ^ (r / q).num + LvlK.x 0 ^ (-(r / q).num)) * LvlK.const ((1 / 2 : ℚ) : QI)

theorem neg_div_den {r : ℚ} (hd : (r / q).den = 1) : (-r / q).den = 1 := by
  rw [neg_div, Rat.neg_den, hd]

theorem neg_div_num (r : ℚ) : (-r / q).num = -(r / q).num := by rw [neg_div, Rat.neg_num]

theorem nf_sinK {r : ℚ} (hr : r ≠ 0) (hd : (r / q).den = 1) :
    nf q A (T0Expr.sinK r) = some (mono (sinV q r)) := by
  have h2 : (LvlK.const 2 * LvlK.const ι : LvlK QI 0) ≠ 0 :=
    mul_ne_zero (by rw [Ne, const_eq_zero]; exact two_ne_zero) (by rw [Ne, const_eq_zero]; exact ι_ne_zero)
  have e1 := nf_exp_trig (q := q) (A := A) (trigNode_argK hr) hd
  have e2 := nf_exp_trig (q := q) (A := A) (trigNode_negArgK hr) (neg_div_den hd)
  rw [neg_div_num] at e2
  unfold T0Expr.sinK sinV
  rw [nf_mul (nf_add e1 (nf_neg e2)) (nf_inv (nf_mul (nf_cst 2) (nf_cst ι)) h2), sub_eq_add_neg]

theorem nf_cosK {r : ℚ} (hr : r ≠ 0) (hd : (r / q).den = 1) :
    nf q A (T0Expr.cosK r) = some (mono (cosV q r)) := by
  have e1 := nf_exp_trig (q := q) (A := A) (trigNode_argK hr) hd
  have e2 := nf_exp_trig (q := q) (A := A) (trigNode_negArgK hr) (neg_div_den hd)
  rw [neg_div_num] at e2
  unfold T0Expr.cosK cosV
  rw [nf_mul (nf_add e1 e2) (nf_cst _)]

theorem sinV_sym (q r : ℚ) : sinV q r ∈ Sym := by
  show κh _ = jh _
  simp only [sinV, map_mul, map_sub, map_inv₀, κh_x, jh_x, κh_const, jh_const, κ_ι, neg_neg, map_neg,
    map_ofNat]
  ring

theorem cosV_sym (q r : ℚ) : cosV q r ∈ Sym := by
  show κh _ = jh _
  simp only [cosV, map_mul, map_add, κh_x, jh_x, κh_const, jh_const, κ_rat, neg_neg]
  ring

theorem const_sym (c : ℚ) : LvlK.const (c : QI) ∈ Sym := by
  show κh _ = jh _
  rw [κh_const, jh_const, κ_rat]

theorem mono_ne_nil {c : LvlK QI 0} (h : mono c ≠ []) : c ≠ 0 := by
  intro h0; apply h; simp [mono, h0]

/-- **The normal form of a T0 expression** (multiples dividing by `q`, no inverse of a zero normal form): one
term `(0, c)`, with `c` real-symmetric. -/
theorem nf_T0 (q : ℚ) : ∀ te : T0Expr, (∀ r ∈ te.rs, r ≠ 0 ∧ (r / q).den = 1) →
    (∀ a ∈ te.invArgs, nf q (.cst 1) a.toK ≠ some []) →
    ∃ c, nf q (.cst 1) te.toK = some (mono c) ∧ c ∈ Sym := by
  intro te
  induction te with
  | rat c => intro _ _; exact ⟨_, nf_cst _, const_sym c⟩
  | sin r =>
    intro hr _
    obtain ⟨h1, h2⟩ := hr r (by simp [T0Expr.rs])
    exact ⟨_, nf_sinK h1 h2, sinV_sym q r⟩
  | cos r =>
    intro hr _
    obtain ⟨h1, h2⟩ := hr r (by simp [T0Expr.rs])
    exact ⟨_, nf_cosK h1 h2, cosV_sym q r⟩
  | tan r =>
    intro hr hi
    obtain ⟨h1, h2⟩ := hr r (by simp [T0Expr.rs])
    have hc := nf_cosK (A := .cst 1) h1 h2
    have h0 : cosV q r ≠ 0 := mono_ne_nil fun h => hi (.cos r) (by simp [T0Expr.invArgs])
      (by simp only [T0Expr.toK]; rw [hc, h])
    exact ⟨_, nf_mul (nf_sinK h1 h2) (nf_inv hc h0), Sym.mul_mem (sinV_sym q r) (Sym.inv_mem (cosV_sym q r))⟩
  | cot r =>
    intro hr hi
    obtain ⟨h1, h2⟩ := hr r (by simp [T0Expr.rs])
    have hs := nf_sinK (A := .cst 1) h1 h2
    have h0 : sinV q r ≠ 0 := mono_ne_nil fun h => hi (.sin r) (by simp [T0Expr.invArgs])
      (by simp only [T0Expr.toK]; rw [hs, h])
    exact ⟨_, nf_mul (nf_cosK h1 h2) (nf_inv hs h0), Sym.mul_mem (cosV_sym q r) (Sym.inv_mem (sinV_sym q r))⟩
  | sec r =>
    intro hr hi
    obtain ⟨h1, h2⟩ := hr r (by simp [T0Expr.rs])
    have hc := nf_cosK (A := .cst 1) h1 h2
    have h0 : cosV q r ≠ 0 := mono_ne_nil fun h => hi (.cos r) (by simp [T0Expr.invArgs])
      (by simp only [T0Expr.toK]; rw [hc, h])
    exact ⟨_, nf_inv hc h0, Sym.inv_mem (cosV_sym q r)⟩
  | csc r =>
    intro hr hi
    obtain ⟨h1, h2⟩ := hr r (by simp [T0Expr.rs])
    have hs := nf_sinK (A := .cst 1) h1 h2
    have h0 : sinV q r ≠ 0 := mono_ne_nil fun h => hi (.sin r) (by simp [T0Expr.invArgs])
      (by simp only [T0Expr.toK]; rw [hs, h])
    exact ⟨_, nf_inv hs h0, Sym.inv_mem (sinV_sym q r)⟩
  | add a b iha ihb =>
    intro hr hi
    obtain ⟨x, hx, hxs⟩ := iha (fun r h => hr r (by simp [T0Expr.rs, h]))
      (fun a' h => hi a' (by simp [T0Expr.invArgs, h]))
    obtain ⟨y, hy, hys⟩ := ihb (fun r h => hr r (by simp [T0Expr.rs, h]))
      (fun a' h => hi a' (by simp [T0Expr.invArgs, h]))
    exact ⟨_, nf_add hx hy, Sym.add_mem hxs hys⟩
  | mul a b iha ihb =>
    intro hr hi
    obtain ⟨x, hx, hxs⟩ := iha (fun r h => hr r (by simp [T0Expr.rs, h]))
      (fun a' h => hi a' (by simp [T0Expr.invArgs, h]))
    obtain ⟨y, hy, hys⟩ := ihb (fun r h => hr r (by simp [T0Expr.rs, h]))
      (fun a' h => hi a' (by simp [T0Expr.invArgs, h]))
    exact ⟨_, nf_mul hx hy, Sym.mul_mem hxs hys⟩
  | neg a iha =>
    intro hr hi
    obtain ⟨x, hx, hxs⟩ := iha (fun r h => hr r (by simpa [T0Expr.rs] using h))
      (fun a' h => hi a' (by simpa [T0Expr.invArgs] using h))
    exact ⟨_, nf_neg hx, Sym.neg_mem hxs⟩
  | inv a iha =>
    intro hr hi
    obtain ⟨x, hx, hxs⟩ := iha (fun r h => hr r (by simpa [T0Expr.rs] using h))
      (fun a' h => hi a' (by simp [T0Expr.invArgs, h]))
    have h0 : x ≠ 0 := mono_ne_nil fun h => hi a (by simp [T0Expr.invArgs]) (by rw [hx, h])
    exact ⟨_, nf_inv hx h0, Sym.inv_mem hxs⟩
  | zpow a k iha =>
    intro hr hi
    obtain ⟨x, hx, hxs⟩ := iha (fun r h => hr r (by simpa [T0Expr.rs] using h))
      (fun a' h => hi a' (by simp [T0Expr.invArgs, h]))
    have h0 : k < 0 → x ≠ 0 := fun hk => mono_ne_nil fun h => hi a (by simp [T0Expr.invArgs, hk])
      (by rw [hx, h])
    exact ⟨_, nf_zpow hx k h0, Sym.zpow_mem hxs k⟩


/-! ## Realness through the Möbius change -/

theorem κ_im (z : QI) : (κ z).im = -z.im := by
  have hz : z = (z.re : QI) + (z.im : QI) * ι := by ext <;> simp [ι, QF.ω]
  conv_lhs => rw [hz]
  simp only [map_add, map_mul, κ_rat, κ_ι]
  simp [ι, QF.ω]

theorem im_eq_zero_of_fixed {z : QI} (h : κ z = z) : z.im = 0 := by
  have := κ_im z; rw [h] at this; linarith

theorem realPoly_of_fixed {p : Poly QI} (h : polyMapF κ p = p) : ∃ n, realPoly p = some n := by
  have hall : ((List.range (p.natDegree + 1)).map p.coeff).all (·.im = 0) = true := by
    rw [List.all_eq_true]
    intro z hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hz
    have hc := congrArg (fun r : Poly QI => r.toPoly.coeff i) h
    simp only [polyMapF_toPoly, Polynomial.coeff_map] at hc
    rw [decide_eq_true_eq, CompPoly.CPolynomial.coeff_toPoly]
    exact im_eq_zero_of_fixed hc
  unfold realPoly
  simp only [hall, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- A coefficient-real element of `ℚ(i)(t)` (fixed by `κ`) passes `realQ`. -/
theorem realQ_of_fixed {w : LvlK QI 0} (h : ratFuncMap κ (toRK w) = toRK w) : ∃ g, realQ w = some g := by
  have hf : Frac.mapF κ (show Frac QI from w) = w :=
    Frac.toRF_injective (by rw [Frac.toRF_mapF]; exact h)
  obtain ⟨hn, hd⟩ := Frac.mapF_num_den κ (show Frac QI from w)
  rw [hf] at hn hd
  obtain ⟨n, hn'⟩ := realPoly_of_fixed hn.symm
  obtain ⟨d, hd'⟩ := realPoly_of_fixed hd.symm
  exact ⟨n.eval₂ (Frac.C : ℚ →+* Frac ℚ) (Lvl.x 0) / d.eval₂ (Frac.C : ℚ →+* Frac ℚ) (Lvl.x 0),
    by simp [realQ, hn', hd']⟩

theorem mobU_deg : 1 ≤ degXK mobU := by decide +kernel

/-- `M = (1 + i·t)/(1 − i·t)` in `ℚ(i)(t)`. -/
noncomputable def M : RatFunc QI := toRK mobU

theorem M_eq : M = (1 + RatFunc.C ι * RatFunc.X) / (1 - RatFunc.C ι * RatFunc.X) := by
  simp [M, mobU, map_div₀, toRK_const, toRK_x]

theorem κ_M : ratFuncMap κ M = M⁻¹ := by
  rw [M_eq, map_div₀, inv_div]
  simp [ratFuncMap_C, ratFuncMap_X, κ_ι, sub_eq_add_neg]

theorem substRF_C' {u : RatFunc QI} (hu : ¬∃ c, u = RatFunc.C c) (c : QI) :
    substRF u hu (RatFunc.C c) = RatFunc.C c := by
  rw [← RatFunc.algebraMap_eq_C]; exact (substRF u hu).commutes c

theorem substRF_congr {u v : RatFunc QI} (huv : u = v) (hu : ¬∃ c, u = RatFunc.C c)
    (hv : ¬∃ c, v = RatFunc.C c) (g : RatFunc QI) : substRF u hu g = substRF v hv g := by
  subst huv; rfl

theorem map_substRF {u : RatFunc QI} (hu : ¬∃ c, u = RatFunc.C c) (hu' : ¬∃ c, ratFuncMap κ u = RatFunc.C c)
    (g : RatFunc QI) : ratFuncMap κ (substRF u hu g) = substRF _ hu' (ratFuncMap κ g) := by
  have := ringHom_ext_RF (f := (ratFuncMap κ).comp (substRF u hu).toRingHom)
    (g := (substRF _ hu').toRingHom.comp (ratFuncMap κ))
    (fun c => by simp [ratFuncMap_C, substRF_C'])
    (by simp [substRF_X, ratFuncMap_X])
  exact congrArg (fun F => F g) this

theorem substRF_comp {u v : RatFunc QI} (hu : ¬∃ c, u = RatFunc.C c) (hv : ¬∃ c, v = RatFunc.C c)
    (huv : ¬∃ c, substRF u hu v = RatFunc.C c) (g : RatFunc QI) :
    substRF u hu (substRF v hv g) = substRF _ huv g := by
  have := ringHom_ext_RF (f := (substRF u hu).toRingHom.comp (substRF v hv).toRingHom)
    (g := (substRF _ huv).toRingHom)
    (fun c => by simp [substRF_C'])
    (by simp [substRF_X])
  exact congrArg (fun F => F g) this

theorem not_const_of_eq {u v : RatFunc QI} (h : u = v) (hv : ¬∃ c, v = RatFunc.C c) : ¬∃ c, u = RatFunc.C c :=
  h ▸ hv

/-- **Realness:** for real-symmetric `c`, `c(u(t))` has real coefficients. -/
theorem toT_fixed {c : LvlK QI 0} (hc : c ∈ Sym) : ratFuncMap κ (toRK (toT c)) = toRK (toT c) := by
  have hM : ¬∃ a, M = RatFunc.C a := not_const_of_degXK mobU mobU_deg
  have hMi : ¬∃ a, M⁻¹ = RatFunc.C a := by
    rintro ⟨a, ha⟩; exact hM ⟨a⁻¹, by rw [← inv_inv M, ha, map_inv₀]⟩
  rw [toT, toRK_subst _ _ mobU_deg]
  change ratFuncMap κ (substRF M hM (toRK c)) = substRF M hM (toRK c)
  rw [map_substRF hM (not_const_of_eq κ_M hMi), substRF_congr κ_M _ hMi]
  have hsym : ratFuncMap κ (toRK c) = substRF (RatFunc.X : RatFunc QI)⁻¹ X_inv_not_const (toRK c) := hc
  have hX : substRF M⁻¹ hMi (RatFunc.X : RatFunc QI)⁻¹ = M := by rw [map_inv₀, substRF_X, inv_inv]
  rw [hsym, substRF_comp hMi X_inv_not_const (not_const_of_eq hX hM), substRF_congr hX _ hM]

theorem invTp_fixed (q : ℚ) : ratFuncMap κ (toRK (invTp q)) = toRK (invTp q) := by
  simp [invTp, map_div₀, toRK_x, ratFuncMap_X, map_ofNat]



/-! ## Rational expressions: `integrateExpr` answers `integral` -/

/-- No `exp` and no `log` in an expression. -/
def NoEL : Expr → Prop
  | .x | .rat _ => True
  | .add a b | .mul a b => NoEL a ∧ NoEL b
  | .neg a | .inv a | .zpow a _ => NoEL a
  | .exp _ | .log _ => False

theorem noEL_allSub : ∀ {e : Expr}, NoEL e → ∀ s ∈ e.allSub, NoEL s := by
  intro e
  induction e with
  | x => intro h s hs; simp [Expr.allSub] at hs; subst hs; trivial
  | rat q => intro h s hs; simp [Expr.allSub] at hs; subst hs; trivial
  | add a b iha ihb =>
    intro h s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · exact iha h.1 s hs
    · exact ihb h.2 s hs
    · exact h
  | mul a b iha ihb =>
    intro h s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · exact iha h.1 s hs
    · exact ihb h.2 s hs
    · exact h
  | neg a iha =>
    intro h s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact iha h s hs
    · exact h
  | inv a iha =>
    intro h s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact iha h s hs
    · exact h
  | zpow a k iha =>
    intro h s hs; simp only [Expr.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact iha h s hs
    · exact h
  | exp a _ => intro h; exact h.elim
  | log a _ => intro h; exact h.elim

theorem noEL_sub {e : Expr} (h : NoEL e) {p : ℕ} {s : Expr} (hp : e.subterms[p]? = some s) : NoEL s :=
  noEL_allSub h s (Expr.mem_subterms.mp (List.mem_of_getElem? hp))

/-- With no `exp`/`log` node, the checker's walk adds no tower step. -/
theorem walk_n_zero {e : Expr} (h : NoEL e) {vs : List (ℕ × Build.Ann)} {s : St}
    (hw : walk e.subterms vs = .ok s) : s.n = 0 := by
  refine walk_induction' (sub := e.subterms) (fun s => s.n = 0) rfl ?_ hw
  intro s p s' _ hv hn
  cases hv with
  | expGen b vb hp _ => exact (noEL_sub h hp).elim
  | logGen b vb _ hp _ => exact (noEL_sub h hp).elim
  | _ => exact hn

/-- On the base tower `risch` answers `integral`. -/
theorem risch_base (f : Lvl 0) : ∃ c hc, risch Tower.base f = .integral c hc := by
  cases h : risch Tower.base f with
  | integral c hc => exact ⟨c, hc, rfl⟩
  | notElementary =>
    exfalso
    obtain ⟨v, logs, roots, hb⟩ := Exp.baseRun_eq_int f
    have : risch Tower.base f = B1.rischB Tower.base f := risch_eq_rischB _ IsRegularTower.base f
    rw [h] at this
    unfold B1.rischB at this
    rw [P11b.runUW_base_eq] at this
    rw [show Run.runX Tower.base f = Run.baseRun f from rfl, hb] at this
    simp only [Exp.ofRunResG] at this
    split at this <;> cases this
  | invalidTower w =>
    exfalso
    have : risch Tower.base f = B1.rischB Tower.base f := risch_eq_rischB _ IsRegularTower.base f
    rw [h] at this
    unfold B1.rischB at this
    split at this <;> (try split at this) <;> cases this
  | unknown r => exact absurd h (QLog.risch_ne_unknown _ f r)

/-- **`integrateExpr` on an expression with no `exp`/`log`** that is defined somewhere: `integral`. -/
theorem integrateExpr_noEL {e : Expr} (h : NoEL e) {L : Type} [Field L] [Differential L] [CharZero L]
    (S : ExpLog L) (X : L) (hX : X′ = 1) (hdef : e.Defined S X) :
    ∃ c o ho cert hc, integrateExpr e = .ran c o ho (.integral cert hc) := by
  have hnf : ∀ m, integrateExpr e ≠ .failed m := integrateExpr_ne_failed e
  unfold integrateExpr at hnf ⊢
  split
  · rename_i c hb
    split
    · rename_i o ho
      obtain ⟨s, hw, -, -, v, -, rfl⟩ := repOf_ok ho
      have hn := walk_n_zero h hw
      obtain ⟨n, T, val⟩ := s
      simp only at hn
      subst hn
      cases T
      obtain ⟨cert, hc, hr⟩ := risch_base v
      exact ⟨c, _, ho, cert, hc, by rw [hr]⟩
    · rename_i m hm
      exfalso; apply hnf m; rw [hb]; simp only; split <;> simp_all
  · rename_i w hb
    split
    · rename_i o ho
      exfalso
      obtain ⟨s, kind, hw, -, -, hrc, rfl⟩ := checkReport_ok ho
      generalize w.rep = r at hrc
      cases hrc with
      | inv b hp _ => exact report_undefined e w _ ho rfl S X hX hdef
      | zpow b k hp _ _ => exact report_undefined e w _ ho rfl S X hX hdef
      | log b hp _ => exact (noEL_sub h hp).elim
      | logConst b _ _ _ _ hp => exact (noEL_sub h hp).elim
      | expConst b _ _ _ _ hp => exact (noEL_sub h hp).elim
      | expRoot b _ _ _ _ hp => exact (noEL_sub h hp).elim
      | logRoot b _ _ _ hp => exact (noEL_sub h hp).elim
    · rename_i m hm
      exfalso; apply hnf m; rw [hb]; simp only; split <;> simp_all
  · rename_i m hb
    exfalso; apply hnf m; rw [hb]

/-- And the routed run gives that answer back: `routeExpr3`'s verdict is `true`. -/
theorem routeExpr3_noEL {e : Expr} (h : NoEL e) {L : Type} [Field L] [Differential L] [CharZero L]
    (S : ExpLog L) (X : L) (hX : X′ = 1) (hdef : e.Defined S X) (pr : Producers) (pr2 : Producers2) :
    (routeExpr3 pr pr2 e).verdict = some true := by
  obtain ⟨c, o, ho, cert, hc, hi⟩ := integrateExpr_noEL h S X hX hdef
  have h1 : routeExpr pr e = .direct (integrateExpr e) := by
    unfold routeExpr; simp [hi, routable]
  have h2 : routeExpr2 pr pr2 e = .base (.direct (integrateExpr e)) := by
    unfold routeExpr2; rw [h1]; simp [hi, routable]
  have h3 : routeExpr3 pr pr2 e = .base (.base (.direct (integrateExpr e))) := by
    unfold routeExpr3; rw [h2]; simp [hi, routable]
  rw [h3, hi]; rfl


/-! ## Assembly: the front end and the run -/

theorem radNode_toK : ∀ te : T0Expr, ∀ s ∈ te.toK.allSub, radNodeK? s = none := by
  intro te
  induction te with
  | add a b iha ihb =>
    intro s hs; simp only [T0Expr.toK, ExprK.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · exact iha s hs
    · exact ihb s hs
    · rfl
  | mul a b iha ihb =>
    intro s hs; simp only [T0Expr.toK, ExprK.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | hs) | rfl
    · exact iha s hs
    · exact ihb s hs
    · rfl
  | neg a iha =>
    intro s hs; simp only [T0Expr.toK, ExprK.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact iha s hs
    · rfl
  | inv a iha =>
    intro s hs; simp only [T0Expr.toK, ExprK.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact iha s hs
    · rfl
  | zpow a k iha =>
    intro s hs; simp only [T0Expr.toK, ExprK.allSub, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact iha s hs
    · rfl
  | _ => simp [T0Expr.toK, T0Expr.sinK, T0Expr.cosK, T0Expr.argK, ExprK.allSub, radNodeK?]

theorem argK_mem : ∀ te : T0Expr, ∀ r ∈ te.rs, ExprK.exp (T0Expr.argK r) ∈ te.toK.allSub := by
  intro te
  induction te with
  | rat _ => intro r hr; simp [T0Expr.rs] at hr
  | add a b iha ihb =>
    intro r hr; simp only [T0Expr.rs, List.mem_append] at hr
    simp only [T0Expr.toK, ExprK.allSub, List.mem_append]
    rcases hr with hr | hr
    · exact Or.inl (Or.inl (iha r hr))
    · exact Or.inl (Or.inr (ihb r hr))
  | mul a b iha ihb =>
    intro r hr; simp only [T0Expr.rs, List.mem_append] at hr
    simp only [T0Expr.toK, ExprK.allSub, List.mem_append]
    rcases hr with hr | hr
    · exact Or.inl (Or.inl (iha r hr))
    · exact Or.inl (Or.inr (ihb r hr))
  | neg a iha => intro r hr; simp only [T0Expr.toK, ExprK.allSub, List.mem_append]; exact Or.inl (iha r hr)
  | inv a iha => intro r hr; simp only [T0Expr.toK, ExprK.allSub, List.mem_append]; exact Or.inl (iha r hr)
  | zpow a k iha => intro r hr; simp only [T0Expr.toK, ExprK.allSub, List.mem_append]; exact Or.inl (iha r hr)
  | _ =>
    intro r hr; simp only [T0Expr.rs, List.mem_singleton] at hr; subst hr
    simp [T0Expr.toK, T0Expr.sinK, T0Expr.cosK, ExprK.allSub]

theorem rs_mem_trigRs {te : T0Expr} {r : ℚ} (hr : r ∈ te.rs) (h0 : r ≠ 0) : r ∈ trigRs te.toK :=
  List.mem_filterMap.mpr ⟨_, ExprK.mem_subterms.mpr (argK_mem te r hr), trigNode_argK h0⟩

theorem leastAbs_isSome_aux (l : List ℚ) (p : ℚ) : ∃ m, l.foldl (fun acc q => match acc with
    | none => some q
    | some p => if |q| < |p| then some q else some p) (some p) = some m := by
  induction l generalizing p with
  | nil => exact ⟨p, rfl⟩
  | cons x l ih => simp only [List.foldl_cons]; split_ifs <;> exact ih _

theorem chooseQ_isSome {rs : List ℚ} {r : ℚ} (hr : r ∈ rs) (h0 : r ≠ 0) : ∃ q, chooseQ rs = some q := by
  obtain ⟨-, -, hdiv, -⟩ := ratGcd_fold_spec rs 0 le_rfl
  have hg : rs.foldl ratGcd 0 ≠ 0 := by
    intro hg; obtain ⟨k, hk⟩ := hdiv r hr; rw [hg] at hk; simp at hk; exact h0 hk.symm
  have hl : ∃ m, leastAbs rs = some m := by
    obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hr)
    unfold leastAbs; rw [List.foldl_cons]; exact leastAbs_isSome_aux xs x
  obtain ⟨m, hm⟩ := hl
  unfold chooseQ
  dsimp only
  simp only [hg, ↓reduceIte, hm]
  exact ⟨_, rfl⟩

theorem radicandK_toK (te : T0Expr) : radicandK te.toK = none := by
  unfold radicandK
  rw [List.filterMap_eq_nil_iff.mpr (fun s hs => radNode_toK te s (ExprK.mem_subterms.mp hs))]
  rfl


/-- **The front end on a T0 expression:** one term `(0, g)` or none. -/
theorem toTrig_T0_form (te : T0Expr) (h : InScopeT0 te) :
    ∃ q aT terms, toTrig te.toK = some ⟨q, aT, terms, etOf aT terms⟩ ∧ (terms = [] ∨ ∃ g, terms = [(0, g)]) := by
  obtain ⟨hne, hr0, hinv⟩ := h
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨q, hq⟩ := chooseQ_isSome (rs_mem_trigRs hr (hr0 r hr)) (hr0 r hr)
  have hd : ∀ r ∈ te.rs, r ≠ 0 ∧ (r / q).den = 1 := fun r hr =>
    ⟨hr0 r hr, (chooseQ_spec hq).2.2 r (rs_mem_trigRs hr (hr0 r hr))⟩
  have hi : ∀ a ∈ te.invArgs, nf q (.cst 1) a.toK ≠ some [] := by
    unfold InvsNonzero at hinv; rw [hq] at hinv; exact hinv
  obtain ⟨c, hc, hcs⟩ := nf_T0 q te hd hi
  obtain ⟨aT, haT⟩ := realQ_of_fixed (toT_fixed Sym.one_mem)
  by_cases c0 : c = 0
  · refine ⟨q, aT, [], ?_, Or.inl rfl⟩
    unfold toTrig
    simp [hq, radicandK_toK, hc, mono, c0, haT]
  · obtain ⟨g, hg⟩ := realQ_of_fixed (w := toT c * invTp q)
      (by rw [map_mul, map_mul, toT_fixed hcs, invTp_fixed])
    refine ⟨q, aT, [(0, g)], ?_, Or.inr ⟨g, rfl⟩⟩
    unfold toTrig
    simp [hq, radicandK_toK, hc, mono, c0, haT, hg]

theorem noEL_polyExpr (p : Poly ℚ) : NoEL (polyExpr p) := by
  have : ∀ (l : List ℕ) (acc : Expr), NoEL acc →
      NoEL (l.foldl (fun acc i => Expr.add (.mul acc .x) (.rat (p.coeff i))) acc) := by
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons a l ih => intro acc h; exact ih _ ⟨⟨h, trivial⟩, trivial⟩
  exact this _ _ trivial

theorem noEL_lvlExpr (g : Lvl 0) : NoEL (lvlExpr g) := ⟨noEL_polyExpr _, noEL_polyExpr _⟩

theorem x_transcendental : ∀ p : Polynomial ℚ, p ≠ 0 → p.eval₂ (Rat.castHom (Lvl 0)) (Lvl.x 0) ≠ 0 := by
  intro p hp h0
  apply hp
  have h1 := congrArg (toRK (K := ℚ)) h0
  rw [Polynomial.hom_eval₂, map_zero, show (toRK (K := ℚ)).comp (Rat.castHom (Lvl 0)) =
    algebraMap ℚ (RatFunc ℚ) from RingHom.ext_rat _ _, show toRK (K := ℚ) (Lvl.x 0) = RatFunc.X from toRK_x,
    ← RatFunc.algebraMap_X, ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply,
    Polynomial.aeval_X_left_apply] at h1
  exact (IsFractionRing.injective (Polynomial ℚ) (RatFunc ℚ)) (by rw [h1, map_zero])

/-- The rational expression `e_t` is defined in the tower model of `ℚ(x)`, at `x`. -/
theorem et_routes (aT : Lvl 0) (terms : List (ℚ × Lvl 0)) (ht : terms = [] ∨ ∃ g, terms = [(0, g)])
    (pr : Producers) (pr2 : Producers2) : (routeExpr3 pr pr2 (etOf aT terms)).verdict = some true := by
  let _ : Differential (Lvl 0) := ⟨Tower.base.D⟩
  have hX : (Lvl.x 0 : Lvl 0)′ = 1 := Build.Tower.D_x Tower.base
  let S := towerExpLog Tower.base IsRegularTower.base
  rcases ht with rfl | ⟨g, rfl⟩
  · exact routeExpr3_noEL (e := .rat 0) trivial S (Lvl.x 0) hX trivial pr pr2
  · have he : etOf aT [(0, g)] = .add (.rat 0) (lvlExpr g) := by simp [etOf]
    rw [he]
    exact routeExpr3_noEL (e := .add (.rat 0) (lvlExpr g)) ⟨trivial, noEL_lvlExpr g⟩ S (Lvl.x 0) hX
      ⟨trivial, (lvlExpr_spec S x_transcendental g).1⟩ pr pr2

theorem routeTrig3_complete_T0' (te : T0Expr) (h : InScopeT0 te) (pr : Producers) (pr2 : Producers2) :
    (routeTrig3 pr pr2 te.toK).verdict = some true := by
  obtain ⟨q, aT, terms, hp, ht⟩ := toTrig_T0_form te h
  rw [routeTrig3_eq pr pr2 _ _ hp]
  exact et_routes aT terms ht pr pr2

theorem toTrig_T0' (te : T0Expr) (h : InScopeT0 te) :
    ∃ p, toTrig te.toK = some p ∧ p.terms.all (fun t => t.1 = 0) = true := by
  obtain ⟨q, aT, terms, hp, ht⟩ := toTrig_T0_form te h
  refine ⟨_, hp, ?_⟩
  rcases ht with rfl | ⟨g, rfl⟩ <;> simp


/-- An inverse's argument is a sub-expression: its multiples and its own inverses' arguments are `te`'s. -/
theorem invArgs_sub : ∀ (te a : T0Expr), a ∈ te.invArgs →
    (∀ r ∈ a.rs, r ∈ te.rs) ∧ ∀ a' ∈ a.invArgs, a' ∈ te.invArgs := by
  intro te
  induction te with
  | rat _ | sin _ | cos _ => intro a ha; simp [T0Expr.invArgs] at ha
  | tan r | sec r => intro a ha; simp [T0Expr.invArgs] at ha; subst ha; simp [T0Expr.rs, T0Expr.invArgs]
  | cot r | csc r => intro a ha; simp [T0Expr.invArgs] at ha; subst ha; simp [T0Expr.rs, T0Expr.invArgs]
  | add b c ihb ihc | mul b c ihb ihc =>
    intro a ha; simp only [T0Expr.invArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨h1, h2⟩ := ihb a ha
      exact ⟨fun r hr => by simp [T0Expr.rs, h1 r hr], fun a' h => by simp [T0Expr.invArgs, h2 a' h]⟩
    · obtain ⟨h1, h2⟩ := ihc a ha
      exact ⟨fun r hr => by simp [T0Expr.rs, h1 r hr], fun a' h => by simp [T0Expr.invArgs, h2 a' h]⟩
  | neg b ihb =>
    intro a ha; obtain ⟨h1, h2⟩ := ihb a ha
    exact ⟨fun r hr => by simpa [T0Expr.rs] using h1 r hr, fun a' h => by simpa [T0Expr.invArgs] using h2 a' h⟩
  | inv b ihb =>
    intro a ha; simp only [T0Expr.invArgs, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨fun r hr => by simpa [T0Expr.rs] using hr, fun a' h => by simp [T0Expr.invArgs, h]⟩
    · obtain ⟨h1, h2⟩ := ihb a ha
      exact ⟨fun r hr => by simpa [T0Expr.rs] using h1 r hr, fun a' h => by simp [T0Expr.invArgs, h2 a' h]⟩
  | zpow b k ihb =>
    intro a ha; simp only [T0Expr.invArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · split_ifs at ha with hk
      · simp at ha; subst ha
        exact ⟨fun r hr => by simpa [T0Expr.rs] using hr, fun a' h => by simp [T0Expr.invArgs, h]⟩
      · simp at ha
    · obtain ⟨h1, h2⟩ := ihb a ha
      exact ⟨fun r hr => by simpa [T0Expr.rs] using h1 r hr, fun a' h => by simp [T0Expr.invArgs, h2 a' h]⟩

/-- Where `te` is defined, every inverse's argument is defined and nonzero. -/
theorem invArgs_defined {L : Type} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L) :
    ∀ (te a : T0Expr), te.toK.Defined σ S X → a ∈ te.invArgs →
      a.toK.Defined σ S X ∧ a.toK.eval σ S X ≠ 0 := by
  intro te
  induction te with
  | rat _ | sin _ | cos _ => intro a _ ha; simp [T0Expr.invArgs] at ha
  | tan r | sec r | cot r | csc r =>
    intro a hd ha; simp [T0Expr.invArgs] at ha; subst ha
    simp only [T0Expr.toK, ExprK.Defined] at hd ⊢
    first | exact hd.2 | exact hd
  | add b c ihb ihc | mul b c ihb ihc =>
    intro a hd ha; simp only [T0Expr.invArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · exact ihb a hd.1 ha
    · exact ihc a hd.2 ha
  | neg b ihb => intro a hd ha; exact ihb a hd ha
  | inv b ihb =>
    intro a hd ha; simp only [T0Expr.invArgs, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact hd
    · exact ihb a hd.1 ha
  | zpow b k ihb =>
    intro a hd ha; simp only [T0Expr.invArgs, List.mem_append] at ha
    rcases ha with ha | ha
    · split_ifs at ha with hk
      · simp at ha; subst ha; exact ⟨hd.1, hd.2 hk⟩
      · simp at ha
    · exact ihb a hd.1 ha

set_option linter.unusedVariables false in
theorem invArg_zero_exact' (te : T0Expr) (hr : ∀ r ∈ te.rs, r ≠ 0) {q : ℚ}
    (hq : chooseQ (trigRs te.toK) = some q) (a : T0Expr) (ha : a ∈ te.invArgs)
    {L : Type} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (hX : X′ = 1) (hA : σ (ι * (q : QI)) * X ∈ S.A)
    (φ : LvlK QI 0 →+* L) (hφx : φ (LvlK.x 0) = uOf σ S X q) (hφc : ∀ c, φ (LvlK.const c) = σ c)
    (hdef : a.toK.Defined σ S X) :
    (nf q (.cst 1) a.toK = some [] → a.toK.eval σ S X = 0) ∧
    (Function.Injective φ → nf q (.cst 1) a.toK ≠ some [] → a.toK.eval σ S X ≠ 0) := by
  have _ : CharZero L := charZero_of_injective_ringHom σ.injective
  have hq0 := (chooseQ_spec hq).1
  have zero_of : ∀ b : T0Expr, b.toK.Defined σ S X → nf q (.cst 1) b.toK = some [] → b.toK.eval σ S X = 0 :=
    fun b hb h0 => by rw [(nf_sound hq0 hA φ hφx hφc b.toK [] h0 hb).2, tval_nil]
  refine ⟨zero_of a hdef, fun hinj hne => ?_⟩
  obtain ⟨hrs, hia⟩ := invArgs_sub te a ha
  have hd : ∀ r ∈ a.rs, r ≠ 0 ∧ (r / q).den = 1 := fun r h =>
    ⟨hr r (hrs r h), (chooseQ_spec hq).2.2 r (rs_mem_trigRs (hrs r h) (hr r (hrs r h)))⟩
  have hi : ∀ a' ∈ a.invArgs, nf q (.cst 1) a'.toK ≠ some [] := fun a' h h0 => by
    obtain ⟨hd', hne'⟩ := invArgs_defined σ S X a a' hdef h
    exact hne' (zero_of a' hd' h0)
  obtain ⟨c, hc, -⟩ := nf_T0 q a hd hi
  have c0 : c ≠ 0 := mono_ne_nil fun h => hne (by rw [hc, h])
  rw [(nf_sound hq0 hA φ hφx hφc a.toK _ hc hdef).2]
  simp only [mono, c0, ↓reduceIte, tval_cons, tval_nil, add_zero, wA_zero, mul_one]
  exact fun h => c0 (hinj (by rw [h, map_zero]))

end Proofs

/-! ## Statements -/

/-- **T0-Z (the zero test is exact).** For an inverse's argument `a` with normal form `s` in `ℚ(i)(u)`: if `s = []`,
`a` is `0` in every realization where it is defined (`nf_sound`); if `s ≠ []`, `a` is nonzero in every realization
where `u = e^{iqx}` is transcendental over the constants (`φ` injective), e.g. the functions of a real `x`. -/
theorem invArg_zero_exact (te : T0Expr) (hr : ∀ r ∈ te.rs, r ≠ 0) {q : ℚ}
    (hq : chooseQ (trigRs te.toK) = some q) (a : T0Expr) (ha : a ∈ te.invArgs) {L : Type} [Field L] [Differential L] (σ : QI →+* L) (S : ExpLog L) (X : L)
    (hσ : ∀ c : QI, (σ c)′ = 0) (hX : X′ = 1) (hA : σ (ι * (q : QI)) * X ∈ S.A)
    (φ : LvlK QI 0 →+* L) (hφx : φ (LvlK.x 0) = uOf σ S X q) (hφc : ∀ c, φ (LvlK.const c) = σ c)
    (hdef : a.toK.Defined σ S X) :
    (nf q (.cst 1) a.toK = some [] → a.toK.eval σ S X = 0) ∧
    (Function.Injective φ → nf q (.cst 1) a.toK ≠ some [] → a.toK.eval σ S X ≠ 0) :=
  invArg_zero_exact' te hr hq a ha σ S X hσ hX hA φ hφx hφc hdef

/-- **T0-S.** On T0's scope the trig route answers `integral`, for every producer. -/
theorem routeTrig3_complete_T0 (te : T0Expr) (h : InScopeT0 te) (pr : Producers) (pr2 : Producers2) :
    (routeTrig3 pr pr2 te.toK).verdict = some true :=
  routeTrig3_complete_T0' te h pr pr2

/-- **T0-T.** And it passes through the front end with no radicand (the answer is the rational route's). -/
theorem toTrig_T0 (te : T0Expr) (h : InScopeT0 te) :
    ∃ p, toTrig te.toK = some p ∧ p.terms.all (fun t => t.1 = 0) = true :=
  toTrig_T0' te h

end Risch.Trig.T0
