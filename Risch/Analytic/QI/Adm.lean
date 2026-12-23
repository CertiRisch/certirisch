import Risch.Analytic.QI.AnchorDefs

/-!
# ADR 0076 Q2: option (a) (QI-D8 `val0`, `AdmQ`; QI-NV `runQ_khyps_exist`, QI-NE `runQ_notElementary_on`)

Signed off by the lead (2026-12-22, ADR 0076 §7, option (a)): QI-D8 and the hypothesis `hadm : AdmQ e = true` added to
`runQ_khyps_exist`, `runQ_notElementary_on` and `runQ_real_nonvacuous`, texts as in
`notes/research/analytic-model/adr68/qi/s1/QIAdm.lean`. The domain is A3b's `Ac s` (`acDom`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Risch.Analytic.QI

open Filter Topology
open scoped Differential
open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.M2I Risch.Analytic Risch.Printed Risch.Trig
open Risch.Analytic.AC1 Risch.Analytic.AC3 Risch.Analytic.A6b Risch.S2b.E1b

/-! ## QI-D8 -/

/-- **QI-D8.** The value at `0` of a real-analytic-everywhere argument, when it is decided rational by syntax: `x`,
rationals and inverses of nonzero rationals, `+ × −`, nonnegative powers, and `exp`, `sin`, `cos` of arguments whose
value at 0 is `0`. `none` otherwise (a sufficient test only). -/
def val0 : DExpr → Option ℚ
  | .x => some 0
  | .rat q => some q
  | .add a b => do pure ((← val0 a) + (← val0 b))
  | .mul a b => do pure ((← val0 a) * (← val0 b))
  | .neg a => do pure (-(← val0 a))
  | .inv (.rat q) => if q ≠ 0 then some q⁻¹ else none
  | .zpow a k => if 0 ≤ k then do pure ((← val0 a) ^ k.toNat) else none
  | .exp a => if val0 a = some 0 then some 1 else none
  | .sin a => if val0 a = some 0 then some 0 else none
  | .cos a => if val0 a = some 0 then some 1 else none
  | .arctan a => if val0 a = some 0 then some 0 else none
  | _ => none

/-- **QI-D8.** A3b's admissibility, decided by syntax: every trigonometric argument has a rational value at `0` by
`val0` (so it is entire on `ℝ` with a rational value at 0, and its germ `±ι·a` is in `cS s` at every `s`). -/
def AdmQ : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => AdmQ a && AdmQ b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => AdmQ a
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => (val0 a).isSome && AdmQ a
  | .arctan a => AdmQ a && val0 a == some 0
  | _ => false

/-! ## `val0`'s meaning -/

/-- An argument with a `val0` is real-analytic everywhere, with that value at `0`. -/
theorem val0_spec (env : ℕ → ℝ) : ∀ (a : DExpr) (q : ℚ), val0 a = some q →
    (∀ t, AnalyticAt ℝ (fun t => a.val env t) t) ∧ a.val env 0 = q := by
  intro a
  induction a with
  | x => intro q h; simp only [val0, Option.some.injEq] at h; subst h
         exact ⟨fun t => analyticAt_id, by simp [DExpr.val]⟩
  | rat r => intro q h; simp only [val0, Option.some.injEq] at h; subst h
             exact ⟨fun t => analyticAt_const, by simp [DExpr.val]⟩
  | add a b iha ihb =>
    intro q h
    simp only [val0, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, qb, hb, rfl⟩ := h
    obtain ⟨ha1, ha2⟩ := iha qa ha; obtain ⟨hb1, hb2⟩ := ihb qb hb
    exact ⟨fun t => (ha1 t).add (hb1 t), by simp [DExpr.val, ha2, hb2]⟩
  | mul a b iha ihb =>
    intro q h
    simp only [val0, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, qb, hb, rfl⟩ := h
    obtain ⟨ha1, ha2⟩ := iha qa ha; obtain ⟨hb1, hb2⟩ := ihb qb hb
    exact ⟨fun t => (ha1 t).mul (hb1 t), by simp [DExpr.val, ha2, hb2]⟩
  | neg a iha =>
    intro q h
    simp only [val0, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, rfl⟩ := h
    obtain ⟨ha1, ha2⟩ := iha qa ha
    exact ⟨fun t => (ha1 t).neg, by simp [DExpr.val, ha2]⟩
  | inv a iha =>
    intro q h
    cases a with
    | rat r =>
      simp only [val0] at h
      split_ifs at h with hr
      simp only [Option.some.injEq] at h; subst h
      exact ⟨fun t => by simp only [DExpr.val]; exact analyticAt_const, by simp [DExpr.val]⟩
    | _ => simp [val0] at h
  | zpow a k iha =>
    intro q h
    simp only [val0] at h
    split_ifs at h with hk
    simp only [Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, rfl⟩ := h
    obtain ⟨ha1, ha2⟩ := iha qa ha
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    refine ⟨fun t => ?_, ?_⟩
    · simp only [DExpr.val, zpow_natCast]; exact (ha1 t).pow m
    · simp [DExpr.val, ha2]
  | exp a iha =>
    intro q h
    simp only [val0] at h
    split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ha1, ha2⟩ := iha 0 h0
    exact ⟨fun t => (ha1 t).rexp, by simp [DExpr.val, ha2]⟩
  | sin a iha =>
    intro q h
    simp only [val0] at h
    split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ha1, ha2⟩ := iha 0 h0
    exact ⟨fun t => Real.analyticAt_sin.comp (ha1 t), by simp [DExpr.val, ha2]⟩
  | cos a iha =>
    intro q h
    simp only [val0] at h
    split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ha1, ha2⟩ := iha 0 h0
    exact ⟨fun t => Real.analyticAt_cos.comp (ha1 t), by simp [DExpr.val, ha2]⟩
  | arctan a iha =>
    intro q h
    simp only [val0] at h
    split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨ha1, ha2⟩ := iha 0 h0
    exact ⟨fun t => (analyticAt_arctan _).comp (ha1 t), by simp [DExpr.val, ha2]⟩
  | _ => intro q h; simp [val0] at h

/-! ## The reduction at `c = 0` (ADR 0076 §15) -/

/-- `val0` is `valAt 0` where it gives a value. -/
theorem val0_valAt0 : ∀ (a : DExpr) (q : ℚ), val0 a = some q → valAt 0 a = some q := by
  intro a
  induction a with
  | x => intro q h; simpa [val0, valAt] using h
  | rat r => intro q h; simpa [val0, valAt] using h
  | add a b iha ihb | mul a b iha ihb =>
    intro q h
    simp only [val0, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, qb, hb, rfl⟩ := h
    simp [valAt, iha qa ha, ihb qb hb]
  | neg a iha =>
    intro q h
    simp only [val0, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, rfl⟩ := h
    simp [valAt, iha qa ha]
  | inv a iha =>
    intro q h
    cases a with
    | rat r =>
      simp only [val0] at h; split_ifs at h with hr
      simp only [Option.some.injEq] at h; subst h
      simp [valAt, hr]
    | _ => simp [val0] at h
  | zpow a k iha =>
    intro q h
    simp only [val0] at h; split_ifs at h with hk
    simp only [Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, rfl⟩ := h
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp [valAt, iha qa ha]
  | exp a iha | sin a iha | cos a iha | arctan a iha =>
    intro q h; simp only [val0] at h; split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    simp [valAt, iha 0 h0]
  | _ => intro q h; simp [val0] at h

/-- An argument with a `val0` is defined everywhere. -/
theorem val0_defined (t : ℝ) : ∀ (a : DExpr) (q : ℚ), val0 a = some q → a.DefinedAt (fun _ => 0) t := by
  intro a
  induction a with
  | x | rat _ => intro q _; trivial
  | add a b iha ihb | mul a b iha ihb =>
    intro q h
    simp only [val0, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, qb, hb, rfl⟩ := h
    exact ⟨iha qa ha, ihb qb hb⟩
  | neg a iha =>
    intro q h
    simp only [val0, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, rfl⟩ := h
    exact iha qa ha
  | inv a iha =>
    intro q h
    cases a with
    | rat r =>
      simp only [val0] at h; split_ifs at h with hr
      exact ⟨trivial, by simp [DExpr.val]; exact_mod_cast hr⟩
    | _ => simp [val0] at h
  | zpow a k iha =>
    intro q h
    simp only [val0] at h; split_ifs at h with hk
    simp only [Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, rfl⟩ := h
    exact ⟨iha qa ha, .inl hk⟩
  | exp a iha | sin a iha | cos a iha | arctan a iha =>
    intro q h; simp only [val0] at h; split_ifs at h with h0
    exact iha 0 h0
  | _ => intro q h; simp [val0] at h

/-- **QI-D9's reduction (1):** `AdmQ` implies `AdmQAt 0`. -/
theorem admQ_imp_at0 : ∀ e : DExpr, AdmQ e = true → AdmQAt 0 e = true := by
  intro e
  induction e with
  | x | rat _ => intro _; rfl
  | add a b iha ihb | mul a b iha ihb =>
    intro h; simp only [AdmQ, AdmQAt, Bool.and_eq_true] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | neg a ih | inv a ih | zpow a _ ih | exp a ih | log a ih =>
    intro h; simp only [AdmQ, AdmQAt] at h ⊢; exact ih h
  | sin a ih | cos a ih | tan a ih | cot a ih | sec a ih | csc a ih =>
    intro h
    simp only [AdmQ, AdmQAt, Bool.and_eq_true, Option.isSome_iff_exists] at h ⊢
    obtain ⟨⟨q, hq⟩, h2⟩ := h
    exact ⟨⟨q, val0_valAt0 a q hq⟩, ih h2⟩
  | arctan a ih =>
    intro h
    simp only [AdmQ, AdmQAt, Bool.and_eq_true, beq_iff_eq] at h ⊢
    exact ⟨ih h.1, val0_valAt0 a 0 h.2⟩
  | _ => intro h; simp [AdmQ] at h

/-- **QI-D9's reduction (2):** on an `AdmQ` input every point is reachable from `0` (its trigonometric and arctan
arguments have a `val0`, so they are defined everywhere). -/
theorem segOK_of_admQ : ∀ (e : DExpr), AdmQ e = true → ∀ s : ℝ, SegOK 0 s e := by
  intro e
  induction e with
  | x | rat _ => intro _ s a ha; simp [segArgs] at ha
  | add a b iha ihb | mul a b iha ihb =>
    intro h s y hy t ht
    simp only [AdmQ, Bool.and_eq_true] at h
    simp only [segArgs, List.mem_append] at hy
    rcases hy with hy | hy
    · exact iha h.1 s y hy t ht
    · exact ihb h.2 s y hy t ht
  | neg a ih | inv a ih | zpow a _ ih | exp a ih | log a ih =>
    intro h s y hy t ht; simp only [AdmQ] at h; simp only [segArgs] at hy; exact ih h s y hy t ht
  | sin a ih | cos a ih | tan a ih | cot a ih | sec a ih | csc a ih =>
    intro h s y hy t ht
    simp only [AdmQ, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨q, hq⟩, h2⟩ := h
    simp only [segArgs, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact val0_defined t _ q hq
    · exact ih h2 s y hy t ht
  | arctan a ih =>
    intro h s y hy t ht
    simp only [AdmQ, Bool.and_eq_true, beq_iff_eq] at h
    simp only [segArgs, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact val0_defined t _ 0 h.2
    · exact ih h.1 s y hy t ht
  | _ => intro h; simp [AdmQ] at h

/-! ## The domain `Ac s` -/

/-- A3b's domain at a real point as an `ExpDomain`: `exp` is injective on `Cset s` (`Ec_injOn`). -/
def acDom (s : ℝ) : ExpDomain (s : ℂ) where
  A := Ac s
  an := by rintro _ ⟨f, hf, u, hu, hfu, rfl⟩; exact ⟨f, hf, rfl⟩
  inj := by
    rintro _ ⟨f, hf, u, hu, hfu, rfl⟩ h1
    have hm : mk (s : ℂ) f hf.meromorphicAt ∈ Cset s := ⟨f, hf, u, hu, hfu, rfl⟩
    have h0 : (0 : M (s : ℂ)) ∈ Cset s := (Ac s).zero_mem
    refine Ec_injOn hm h0 ?_
    rw [Ec_mk hf hm, ← expAn_mk hf, h1]
    have hz : (0 : M (s : ℂ)) = mk (s : ℂ) (fun _ => 0) analyticAt_const.meromorphicAt := by
      rfl
    rw [hz, Ec_mk analyticAt_const (hz ▸ h0), mk_one, mk_eq_mk]
    exact .of_forall fun z => by simp

/-! ## The readings -/

section Readings

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]

/-- The principal branches give the principal reading. -/
theorem cvalκ_LprinK (κ : K →+* ℂ) : ∀ e : ExprK K, cvalκ κ (LprinK κ) e = cvalP κ e := by
  intro e
  induction e with
  | x | cst _ => rfl
  | add a b iha ihb | mul a b iha ihb => simp only [cvalκ, cvalP, iha, ihb]
  | neg a ih | inv a ih | exp a ih => simp only [cvalκ, cvalP, ih]
  | zpow a k ih => simp only [cvalκ, cvalP, ih]
  | log a _ => rfl

/-- What `KHypsκ` needs of one subterm, at a real `s`, for the principal branches and `acDom s`. A log's argument
is analytic and in the slit plane at `s`, and its principal log's germ is in `Cset s` (ADR 0076 §13: this replaces
"a positive real argument near `s`", which only real logs meet). -/
def GoodSub (κ : K →+* ℂ) (c : ℚ) (s : ℝ) : ExprK K → Prop
  | .exp a => ∀ h : AnalyticAt ℂ (cvalP κ a) s, mk (s : ℂ) (cvalP κ a) h.meromorphicAt ∈ CsetAt c s
  | .log a => AnalyticAt ℂ (cvalP κ a) s ∧ cvalP κ a s ∈ Complex.slitPlane ∧
      ∀ h : AnalyticAt ℂ (fun z => Complex.log (cvalP κ a z)) s,
        mk (s : ℂ) (fun z => Complex.log (cvalP κ a z)) h.meromorphicAt ∈ CsetAt c s
  | .inv a => cvalP κ a s ≠ 0
  | .zpow a k => k < 0 → cvalP κ a s ≠ 0
  | _ => True

/-- The trigonometric germs `±κ(ι)·a`, `a` with a rational value at `c` and defined along `[c, s]`, are admissible
at the anchor `c`. -/
theorem trig_mem (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (c : ℚ) (a : DExpr) (ka : ExprK K)
    (hka : lowerQ ι a = some ka) (q : ℚ) (hq : valAt c a = some q) (s : ℝ)
    (hseg : ∀ t ∈ Set.uIcc (c : ℝ) s, a.DefinedAt (fun _ => 0) t)
    (ha : ∀ᶠ t : ℝ in 𝓝 s, cvalP κ ka t = (a.val (fun _ => 0) t : ℂ)) :
    GoodSub κ c s (.exp (.mul (.cst ι) ka)) ∧ GoodSub κ c s (.exp (.neg (.mul (.cst ι) ka))) := by
  have hadm : ImAdmAt c s (fun t => a.val (fun _ => 0) t) :=
    ⟨fun t ht => analyticAt_val_of_lower κ ι hκ a ka hka t (hseg t ht), q, (valAt_spec c a q hq).2⟩
  rcases kappa_iota κ ι hκ with hi | hi
  · refine ⟨fun h => ⟨_, h, _, hadm, ?_, rfl⟩, fun h => ⟨_, h, _, hadm.neg, ?_, rfl⟩⟩
    · filter_upwards [ha] with t ht; simp [cvalP, hi, ht]
    · filter_upwards [ha] with t ht; simp [cvalP, hi, ht]
  · refine ⟨fun h => ⟨_, h, _, hadm.neg, ?_, rfl⟩, fun h => ⟨_, h, _, hadm.neg.neg, ?_, rfl⟩⟩
    · filter_upwards [ha] with t ht; simp [cvalP, hi, ht]
    · filter_upwards [ha] with t ht; simp [cvalP, hi, ht]

theorem two_iota_ne (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (c : ℚ) (s : ℝ) :
    GoodSub κ c s (.inv (.mul (.cst 2) (.cst ι))) := by
  have : κ ι ≠ 0 := fun h => by rw [h] at hκ; simp at hκ
  simp [GoodSub, cvalP, this]

theorem good_sinQ (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (c : ℚ) (s : ℝ) (ka : ExprK K)
    (hka : ∀ t ∈ ka.allSub, GoodSub κ c s t) (h1 : GoodSub κ c s (.exp (.mul (.cst ι) ka)))
    (h2 : GoodSub κ c s (.exp (.neg (.mul (.cst ι) ka)))) : ∀ t ∈ (sinQ ι ka).allSub, GoodSub κ c s t := by
  have h3 := two_iota_ne κ ι hκ c s
  simp only [sinQ, ExprK.allSub, List.forall_mem_append, List.forall_mem_singleton]
  repeat' apply And.intro
  all_goals first | exact hka | exact h1 | exact h2 | exact h3 | trivial

theorem good_cosQ (κ : K →+* ℂ) (ι : K) (c : ℚ) (s : ℝ) (ka : ExprK K)
    (hka : ∀ t ∈ ka.allSub, GoodSub κ c s t) (h1 : GoodSub κ c s (.exp (.mul (.cst ι) ka)))
    (h2 : GoodSub κ c s (.exp (.neg (.mul (.cst ι) ka)))) : ∀ t ∈ (cosQ ι ka).allSub, GoodSub κ c s t := by
  simp only [cosQ, ExprK.allSub, List.forall_mem_append, List.forall_mem_singleton]
  repeat' apply And.intro
  all_goals first | exact hka | exact h1 | exact h2 | trivial

/-- **The arctan logs are admissible at the anchor (ADR 0076 §13, §15).** `log(1 + σ·b)` for `σ = ±i`, `b` read
near `s` as a function `A` analytic along `[c, s]` with `A c = 0`: the imaginary part `Im log(1 + σ·A(t))` is analytic
along `[c, s]` and `0` at `c`. Without `A c = 0` it can fail: `arctan(x + 1)` at `c = 0` gives `∓π/4`
(`Test/Adr76Arctan.lean`). -/
theorem good_log_one_add (κ : K →+* ℂ) (c : ℚ) (s : ℝ) (σ : ℂ) (hσ : σ = Complex.I ∨ σ = -Complex.I) (b : ExprK K)
    (A : ℝ → ℝ) (hA : ∀ t ∈ Set.uIcc (c : ℝ) s, AnalyticAt ℝ A t) (hA0 : A c = 0)
    (hb : AnalyticAt ℂ (cvalP κ b) s) (eb : ∀ᶠ t : ℝ in 𝓝 s, cvalP κ b t = A t) (e : ExprK K)
    (he : ∀ z, cvalP κ e z = 1 + σ * cvalP κ b z) : GoodSub κ c s (.log e) := by
  have hre : ∀ y : ℝ, 0 < (1 + σ * (y : ℂ)).re := by
    intro y; rcases hσ with rfl | rfl <;> simp
  have hsl : ∀ y : ℝ, (1 + σ * (y : ℂ)) ∈ Complex.slitPlane := fun y => Complex.mem_slitPlane_iff.2 (Or.inl (hre y))
  have hes : cvalP κ e s = 1 + σ * (A s : ℂ) := by rw [he, eb.self_of_nhds]
  have hean : AnalyticAt ℂ (cvalP κ e) s := by
    have : cvalP κ e = fun z => 1 + σ * cvalP κ b z := funext he
    rw [this]; exact analyticAt_const.add (analyticAt_const.mul hb)
  refine ⟨hean, by rw [hes]; exact hsl _, fun h => ?_⟩
  let u : ℝ → ℝ := fun t => Complex.imCLM (Complex.log (1 + σ * Complex.ofRealCLM (A t)))
  have hu : ∀ t ∈ Set.uIcc (c : ℝ) s, AnalyticAt ℝ u t := by
    intro t ht
    have hin : AnalyticAt ℝ (fun t => 1 + σ * Complex.ofRealCLM (A t)) t :=
      analyticAt_const.add (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _ |>.comp (hA t ht)))
    have hlog : AnalyticAt ℝ Complex.log (1 + σ * Complex.ofRealCLM (A t)) :=
      (analyticAt_clog (hsl (A t))).restrictScalars
    exact (Complex.imCLM.analyticAt _).comp (hlog.comp (f := fun t => 1 + σ * Complex.ofRealCLM (A t)) hin)
  refine ⟨_, h, u, ⟨fun t ht => hu t ht, 0, ?_⟩, ?_, rfl⟩
  · simp [u, hA0]
  · filter_upwards [eb] with t ht
    simp [u, he, ht]

/-- A germ real on the reals near `s` is in `CsetAt c s` (imaginary part `0`). -/
theorem real_memAt {c : ℚ} {s : ℝ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f s) (hre : ∀ᶠ t : ℝ in 𝓝 s, (f t).im = 0) :
    mk (s : ℂ) f hf.meromorphicAt ∈ CsetAt c s :=
  ⟨f, hf, fun _ => ((0 : ℚ) : ℝ), ⟨analyticOnNhd_const, 0, rfl⟩, by simpa using hre, rfl⟩

/-- The unary step: a new node over a lowered child. -/
theorem good_unary {κ : K →+* ℂ} {c : ℚ} {s : ℝ} {ka : ExprK K} {f : ExprK K → ExprK K}
    (hf : (f ka).allSub = ka.allSub ++ [f ka]) (hka : ∀ t ∈ ka.allSub, GoodSub κ c s t) (hn : GoodSub κ c s (f ka)) :
    ∀ t ∈ (f ka).allSub, GoodSub κ c s t := by
  rw [hf]; intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact hka t h
  · rw [List.mem_singleton.1 h]; exact hn

/-- **The induction, at an anchor (ADR 0076 §15).** At a real point `s` reachable from a checked anchor `c`, where
the input is defined, every subterm of its lowering meets `GoodSub` at `c`, for either embedding. -/
theorem lower_good (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (c : ℚ) (s : ℝ) :
    ∀ (e : DExpr) (k : ExprK K), lowerQ ι e = some k → AdmQAt c e = true → SegOK c s e →
      e.DefinedAt (fun _ => 0) s → ∀ t ∈ k.allSub, GoodSub κ c s t := by
  intro e
  induction e with
  | x => intro k hk _ _ _; simp only [lowerQ, Option.some.injEq] at hk; subst hk
         intro t ht; simp only [ExprK.allSub, List.mem_singleton] at ht; subst ht; trivial
  | rat q => intro k hk _ _ _; simp only [lowerQ, Option.some.injEq] at hk; subst hk
             intro t ht; simp only [ExprK.allSub, List.mem_singleton] at ht; subst ht; trivial
  | add a b iha ihb | mul a b iha ihb =>
    intro k hk hadm hseg hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, kb, hkb, rfl⟩ := hk
    simp only [AdmQAt, Bool.and_eq_true] at hadm
    have h1 := iha ka hka hadm.1 (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs.1
    have h2 := ihb kb hkb hadm.2 (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs.2
    intro t ht
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at ht
    rcases ht with (h | h) | h
    · exact h1 t h
    · exact h2 t h
    · subst h; trivial
  | neg a ih =>
    intro k hk hadm hseg hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    exact good_unary (f := ExprK.neg) rfl (ih ka hka hadm (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs) trivial
  | inv a ih =>
    intro k hk hadm hseg hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    have ea := (lowerQ_real κ ι hκ a ka hka s hs.1).2.self_of_nhds
    refine good_unary (f := ExprK.inv) rfl (ih ka hka hadm (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs.1) ?_
    show cvalP κ ka s ≠ 0
    rw [ea]; exact Complex.ofReal_ne_zero.2 hs.2
  | zpow a n ih =>
    intro k hk hadm hseg hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    have ea := (lowerQ_real κ ι hκ a ka hka s hs.1).2.self_of_nhds
    refine good_unary (f := fun b => ExprK.zpow b n) rfl (ih ka hka hadm (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs.1) ?_
    show n < 0 → cvalP κ ka s ≠ 0
    intro hn
    rw [ea]
    rcases hs.2 with h | h
    · exact absurd hn (not_lt.2 h)
    · exact Complex.ofReal_ne_zero.2 h
  | exp a ih =>
    intro k hk hadm hseg hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    have ea := (lowerQ_real κ ι hκ a ka hka s hs).2
    refine good_unary (f := ExprK.exp) rfl (ih ka hka hadm (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs) ?_
    intro h
    exact real_memAt h (by filter_upwards [ea] with t ht; rw [ht]; simp)
  | log a ih =>
    intro k hk hadm hseg hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := lowerQ_real κ ι hκ a ka hka s hs.1
    have h0 : cvalP κ ka s = (a.val (fun _ => 0) s : ℂ) := ea.self_of_nhds
    have hU := ev_real_of_analytic ha (U := {w : ℂ | 0 < w.re}) (isOpen_lt continuous_const Complex.continuous_re)
      (by simp [h0, hs.2])
    have hpos : ∀ᶠ t : ℝ in 𝓝 s, ∃ v : ℝ, 0 < v ∧ cvalP κ ka t = v := by
      filter_upwards [hU, ea] with t h1 h2
      exact ⟨_, by simpa [h2] using h1, h2⟩
    refine good_unary (f := ExprK.log) rfl (ih ka hka hadm (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs.1) ⟨ha, ?_, fun h => ?_⟩
    · rw [h0]; exact Complex.ofReal_mem_slitPlane.2 hs.2
    · refine real_memAt h ?_
      filter_upwards [hpos] with t ⟨v, hv, hv'⟩
      simp only [hv', ← Complex.ofReal_log hv.le, Complex.ofReal_im]
  | sin a ih | cos a ih =>
    intro k hk hadm hseg hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    simp only [AdmQAt, Bool.and_eq_true, Option.isSome_iff_exists] at hadm
    obtain ⟨⟨q, hq⟩, hadm⟩ := hadm
    have hsegA : ∀ t ∈ Set.uIcc (c : ℝ) s, a.DefinedAt (fun _ => 0) t := hseg a (by simp [segArgs])
    obtain ⟨g1, g2⟩ := trig_mem κ ι hκ c a ka hka q hq s hsegA (lowerQ_real κ ι hκ a ka hka s hs).2
    first
      | exact good_sinQ κ ι hκ c s ka (ih ka hka hadm (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs) g1 g2
      | exact good_cosQ κ ι c s ka (ih ka hka hadm (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs) g1 g2
  | arctan a ih =>
    intro k hk hadm hseg hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    simp only [AdmQAt, Bool.and_eq_true, beq_iff_eq] at hadm
    obtain ⟨hadm, h0⟩ := hadm
    obtain ⟨ha, ea⟩ := lowerQ_real κ ι hκ a ka hka s hs
    have hsegA : ∀ t ∈ Set.uIcc (c : ℝ) s, a.DefinedAt (fun _ => 0) t := hseg a (by simp [segArgs])
    have hA : ∀ t ∈ Set.uIcc (c : ℝ) s, AnalyticAt ℝ (fun t => a.val (fun _ => 0) t) t :=
      fun t ht => analyticAt_val_of_lower κ ι hκ a ka hka t (hsegA t ht)
    have hA0 : a.val (fun _ => 0) c = 0 := by simpa using (valAt_spec c a 0 h0).2
    have hc := kappa_iota κ ι hκ
    have hneg : (-κ ι = Complex.I ∨ -κ ι = -Complex.I) := by rcases hc with h | h <;> simp [h]
    have IH := ih ka hka hadm (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs
    have g1 := good_log_one_add κ c s (-κ ι) hneg ka _ hA hA0 ha ea
      (.add (.cst 1) (.neg (.mul (.cst ι) ka))) (fun z => by simp only [cvalP, map_one]; ring)
    have g2 := good_log_one_add κ c s (κ ι) hc ka _ hA hA0 ha ea
      (.add (.cst 1) (.mul (.cst ι) ka)) (fun z => by simp [cvalP])
    simp only [atanQ, ExprK.allSub, List.forall_mem_append, List.forall_mem_singleton]
    repeat' apply And.intro
    all_goals first
      | exact IH | exact g1 | exact g2 | exact g1.1 | exact g1.2.1 | exact g1.2.2 | exact g2.1 | exact g2.2.1
      | exact g2.2.2 | trivial
  | tan a ih | cot a ih | sec a ih | csc a ih =>
    intro k hk hadm hseg hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    simp only [AdmQAt, Bool.and_eq_true, Option.isSome_iff_exists] at hadm
    obtain ⟨⟨q, hq⟩, hadm⟩ := hadm
    obtain ⟨ha, ea⟩ := lowerQ_real κ ι hκ a ka hka s hs.1
    have hsegA : ∀ t ∈ Set.uIcc (c : ℝ) s, a.DefinedAt (fun _ => 0) t := hseg a (by simp [segArgs])
    obtain ⟨g1, g2⟩ := trig_mem κ ι hκ c a ka hka q hq s hsegA ea
    have IH := ih ka hka hadm (segOK_sub hseg fun y hy => by simp [segArgs, hy]) hs.1
    have hS := good_sinQ κ ι hκ c s ka IH g1 g2
    have hC := good_cosQ κ ι c s ka IH g1 g2
    have e0 : cvalP κ ka s = (a.val (fun _ => 0) s : ℂ) := ea.self_of_nhds
    simp only [ExprK.allSub, List.forall_mem_append, List.forall_mem_singleton]
    repeat' apply And.intro
    all_goals first
      | exact hS | exact hC | trivial
      | (show cvalP κ (cosQ ι ka) s ≠ 0
         rw [cvalP_cosQ κ ι hκ, e0, ← Complex.ofReal_cos]; exact_mod_cast hs.2)
      | (show cvalP κ (sinQ ι ka) s ≠ 0
         rw [cvalP_sinQ κ ι hκ, e0, ← Complex.ofReal_sin]; exact_mod_cast hs.2)
  | _ => intro k hk; simp [lowerQ] at hk

/-- From `GoodSub` at `c` on every subterm to `KHypsκ` with the principal branches and `acDomAt c s`. -/
theorem khyps_of_good (κ : K →+* ℂ) (c : ℚ) (s : ℝ) (k : ExprK K) (hg : ∀ t ∈ k.allSub, GoodSub κ c s t) :
    KHypsκ κ k s (LprinK κ) (acDomAt c s) := by
  have hg' : ∀ t ∈ k.subterms, GoodSub κ c s t := fun t ht => hg t (mem_subtermsG.1 ht)
  refine ⟨fun a ha => ?_, fun a ha => ?_, fun a ha h => ?_, fun a ha h => ?_⟩
  · obtain ⟨han, hsl, -⟩ := hg' _ ha
    refine ⟨(analyticAt_clog hsl).comp han, ?_⟩
    have hne : ∀ᶠ z in 𝓝 (s : ℂ), cvalP κ a z ≠ 0 := han.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hsl)
    filter_upwards [hne] with z hz
    rw [cvalκ_LprinK, LprinK, Complex.exp_log hz]
  · obtain ⟨t, ht, h⟩ := cond_nonzero_mem ha
    rw [cvalκ_LprinK]
    rcases h with rfl | ⟨n, hn, rfl⟩
    · exact hg' _ ht
    · exact hg' _ ht hn
  · have e1 : cvalκ κ (LprinK κ) a = cvalP κ a := cvalκ_LprinK κ a
    revert h; rw [e1]; exact hg' _ ha
  · exact (hg' _ ha).2.2 h

end Readings

/-! ## QI-NV and QI-NE (option (a)) -/

theorem ιI_mul_ιI : ιI * ιI = -1 := by decide +kernel

/-- `ℚ(i)` has an embedding into `ℂ` (it has exactly two, `card_emb`). -/
theorem emb_nonempty : Nonempty (KI →+* ℂ) := by
  have h := card_emb (P := Pi)
  have : Nat.card (KI →+* ℂ) ≠ 0 := by rw [h]; exact (lt_of_lt_of_le (by norm_num) Pi.two_le).ne'
  exact (Nat.card_ne_zero.1 this).1

/-- **QI-NV′ (the integrand's layer at an anchor; ADR 0076 §15).** For an answer that ran, a checked anchor `c` and a
real point `s` reachable from `c` where the input is defined, the principal branches and a domain (`acDomAt c s`) meet
`KHypsκ` for the lowered input, for either embedding. -/
theorem runQ_khyps_exist_at (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k)
    (c : ℚ) (hc : AdmQAt c e = true) (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (r : RischResultK o.T o.top) (hr : runQ PE ιI pr e = .ran k' rc o h r) (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1)
    (s : ℝ) (hseg : SegOK c s e) (hs : e.DefinedAt (fun _ => 0) s) :
    ∃ D : ExpDomain (s : ℂ), KHypsκ κ k s (LprinK κ) D :=
  ⟨acDomAt c s, khyps_of_good κ c s k (lower_good κ ιI hκ c s e k hk hc hseg hs)⟩

/-- **QI-NV (the integrand's layer; option (a)).** For an answer that ran on an admissible input, at every real point
where the input is defined, the principal branches and some domain meet `KHypsκ` for the lowered input, for either
embedding: `runQ_khyps_exist_at` at `c = 0`. -/
theorem runQ_khyps_exist (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k)
    (hadm : AdmQ e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (r : RischResultK o.T o.top)
    (hr : runQ PE ιI pr e = .ran k' rc o h r)
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (s : ℝ) (hs : e.DefinedAt (fun _ => 0) s) :
    ∃ D : ExpDomain (s : ℂ), KHypsκ κ k s (LprinK κ) D :=
  runQ_khyps_exist_at pr e k hk 0 (admQ_imp_at0 e hadm) k' rc o h r hr κ hκ s (segOK_of_admQ e hadm s) hs

/-- **QI-NE′ (the headline for `notElementary` at an anchor; ADR 0076 §15).** On any real set `J` containing a point
`s` reachable from a checked anchor `c` where the input is defined, no function elementary on `J` has the integrand as
derivative on `J`. No embedding appears. -/
theorem runQ_notElementary_on_at (pr : ExprK KI → RebaseW KI) (e : DExpr) (c : ℚ) (hc : AdmQAt c e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hseg : SegOK c s e) (hdef : e.DefinedAt (fun _ => 0) s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s)
    (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (e.val (fun _ => 0) t : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z := by
  obtain ⟨k, hk, -⟩ := runQ_ran hr
  obtain ⟨κ⟩ := emb_nonempty
  have hκ : κ ιI * κ ιI = -1 := by rw [← map_mul, ιI_mul_ιI, map_neg, map_one]
  obtain ⟨D, hkh⟩ := runQ_khyps_exist_at pr e k hk c hc k' rc o h _ hr κ hκ s hseg hdef
  have hno := runQ_notElementary_germ pr e k hk k' rc o h hr κ hκ s (LprinK κ) D hkh
  obtain ⟨-, hF, hev⟩ := kbridgeκ κ s (LprinK κ) D k hkh
  obtain ⟨hP, eP⟩ := lowerQ_real κ ιI hκ e k hk s hdef
  have e1 : cvalκ κ (LprinK κ) k = cvalP κ k := cvalκ_LprinK κ k
  have key : ∀ hF' : AnalyticAt ℂ (cvalκ κ (LprinK κ) k) s,
      mk (s : ℂ) (cvalκ κ (LprinK κ) k) hF'.meromorphicAt = mk (s : ℂ) f hf.meromorphicAt := by
    rw [e1]; intro hF'
    exact mk_eq_of_real hF' hf (by filter_upwards [eP, hfe] with t h1 h2; rw [h1, h2])
  rw [hev, key hF] at hno
  exact not_elementaryOn_of_germ hs hf hno

/-- **QI-NE (the headline for `notElementary`; option (a)).** On any real set `J` containing a point `s` where an
admissible input is defined, no function elementary on `J` has the integrand as derivative on `J` (`f` any analytic
function agreeing with the real integrand near `s`). No embedding appears: `runQ_notElementary_on_at` at `c = 0`. -/
theorem runQ_notElementary_on (pr : ExprK KI → RebaseW KI) (e : DExpr) (hadm : AdmQ e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hdef : e.DefinedAt (fun _ => 0) s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s)
    (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (e.val (fun _ => 0) t : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z :=
  runQ_notElementary_on_at pr e 0 (admQ_imp_at0 e hadm) k' rc o h hr hs (segOK_of_admQ e hadm s) hdef f hf hfe

end Risch.Analytic.QI
