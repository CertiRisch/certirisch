import Risch.Analytic.QI.Route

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
def GoodSub (κ : K →+* ℂ) (s : ℝ) : ExprK K → Prop
  | .exp a => ∀ h : AnalyticAt ℂ (cvalP κ a) s, mk (s : ℂ) (cvalP κ a) h.meromorphicAt ∈ Cset s
  | .log a => AnalyticAt ℂ (cvalP κ a) s ∧ cvalP κ a s ∈ Complex.slitPlane ∧
      ∀ h : AnalyticAt ℂ (fun z => Complex.log (cvalP κ a z)) s,
        mk (s : ℂ) (fun z => Complex.log (cvalP κ a z)) h.meromorphicAt ∈ Cset s
  | .inv a => cvalP κ a s ≠ 0
  | .zpow a k => k < 0 → cvalP κ a s ≠ 0
  | _ => True

/-- The trigonometric germs `±κ(ι)·a`, `a` read as an argument with a `val0`, are admissible. -/
theorem trig_mem (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (a : DExpr) (ka : ExprK K) (q : ℚ)
    (hq : val0 a = some q) (s : ℝ) (ha : ∀ᶠ t : ℝ in 𝓝 s, cvalP κ ka t = (a.val (fun _ => 0) t : ℂ)) :
    GoodSub κ s (.exp (.mul (.cst ι) ka)) ∧ GoodSub κ s (.exp (.neg (.mul (.cst ι) ka))) := by
  obtain ⟨han, h0⟩ := val0_spec (fun _ => 0) a q hq
  have hadm : ImAdm s (fun t => a.val (fun _ => 0) t) :=
    ⟨fun t _ => han t, q, h0⟩
  rcases kappa_iota κ ι hκ with hi | hi
  · refine ⟨fun h => ⟨_, h, _, hadm, ?_, rfl⟩, fun h => ⟨_, h, _, hadm.neg, ?_, rfl⟩⟩
    · filter_upwards [ha] with t ht; simp [cvalP, hi, ht]
    · filter_upwards [ha] with t ht; simp [cvalP, hi, ht]
  · refine ⟨fun h => ⟨_, h, _, hadm.neg, ?_, rfl⟩, fun h => ⟨_, h, _, hadm.neg.neg, ?_, rfl⟩⟩
    · filter_upwards [ha] with t ht; simp [cvalP, hi, ht]
    · filter_upwards [ha] with t ht; simp [cvalP, hi, ht]

theorem two_iota_ne (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (s : ℝ) :
    GoodSub κ s (.inv (.mul (.cst 2) (.cst ι))) := by
  have : κ ι ≠ 0 := fun h => by rw [h] at hκ; simp at hκ
  simp [GoodSub, cvalP, this]

theorem good_sinQ (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (s : ℝ) (ka : ExprK K)
    (hka : ∀ t ∈ ka.allSub, GoodSub κ s t) (h1 : GoodSub κ s (.exp (.mul (.cst ι) ka)))
    (h2 : GoodSub κ s (.exp (.neg (.mul (.cst ι) ka)))) : ∀ t ∈ (sinQ ι ka).allSub, GoodSub κ s t := by
  have h3 := two_iota_ne κ ι hκ s
  simp only [sinQ, ExprK.allSub, List.forall_mem_append, List.forall_mem_singleton]
  repeat' apply And.intro
  all_goals first | exact hka | exact h1 | exact h2 | exact h3 | trivial

theorem good_cosQ (κ : K →+* ℂ) (ι : K) (s : ℝ) (ka : ExprK K)
    (hka : ∀ t ∈ ka.allSub, GoodSub κ s t) (h1 : GoodSub κ s (.exp (.mul (.cst ι) ka)))
    (h2 : GoodSub κ s (.exp (.neg (.mul (.cst ι) ka)))) : ∀ t ∈ (cosQ ι ka).allSub, GoodSub κ s t := by
  simp only [cosQ, ExprK.allSub, List.forall_mem_append, List.forall_mem_singleton]
  repeat' apply And.intro
  all_goals first | exact hka | exact h1 | exact h2 | trivial

/-- **The arctan logs are admissible (ADR 0076 §13).** `log(1 + c·b)` for `c = ±i`, `b` read near `s` as a function
`A` real-analytic on `ℝ` with `A 0 = 0` (an arctan argument with `val0 = some 0`): the imaginary part
`Im log(1 + c·A(t))` is analytic on `ℝ` and `0` at `0`. Without `A 0 = 0` it can fail: `arctan(x + 1)` gives `∓π/4`
at `0`, irrational (`Test/Adr76Arctan.lean`). -/
theorem good_log_one_add (κ : K →+* ℂ) (s : ℝ) (c : ℂ) (hc : c = Complex.I ∨ c = -Complex.I) (b : ExprK K)
    (A : ℝ → ℝ) (hA : ∀ t, AnalyticAt ℝ A t) (hA0 : A 0 = 0) (hb : AnalyticAt ℂ (cvalP κ b) s)
    (eb : ∀ᶠ t : ℝ in 𝓝 s, cvalP κ b t = A t) (e : ExprK K) (he : ∀ z, cvalP κ e z = 1 + c * cvalP κ b z) :
    GoodSub κ s (.log e) := by
  have hre : ∀ y : ℝ, 0 < (1 + c * (y : ℂ)).re := by
    intro y; rcases hc with rfl | rfl <;> simp
  have hsl : ∀ y : ℝ, (1 + c * (y : ℂ)) ∈ Complex.slitPlane := fun y => Complex.mem_slitPlane_iff.2 (Or.inl (hre y))
  have hes : cvalP κ e s = 1 + c * (A s : ℂ) := by rw [he, eb.self_of_nhds]
  have hean : AnalyticAt ℂ (cvalP κ e) s := by
    have : cvalP κ e = fun z => 1 + c * cvalP κ b z := funext he
    rw [this]; exact analyticAt_const.add (analyticAt_const.mul hb)
  refine ⟨hean, by rw [hes]; exact hsl _, fun h => ?_⟩
  let u : ℝ → ℝ := fun t => Complex.imCLM (Complex.log (1 + c * Complex.ofRealCLM (A t)))
  have hu : ∀ t, AnalyticAt ℝ u t := by
    intro t
    have hin : AnalyticAt ℝ (fun t => 1 + c * Complex.ofRealCLM (A t)) t :=
      analyticAt_const.add (analyticAt_const.mul (Complex.ofRealCLM.analyticAt _ |>.comp (hA t)))
    have hlog : AnalyticAt ℝ Complex.log (1 + c * Complex.ofRealCLM (A t)) :=
      (analyticAt_clog (hsl (A t))).restrictScalars
    exact (Complex.imCLM.analyticAt _).comp (hlog.comp (f := fun t => 1 + c * Complex.ofRealCLM (A t)) hin)
  refine ⟨_, h, u, ⟨fun t _ => hu t, 0, ?_⟩, ?_, rfl⟩
  · simp [u, hA0]
  · filter_upwards [eb] with t ht
    simp [u, he, ht]

/-- The unary step: a new node over a lowered child. -/
theorem good_unary {κ : K →+* ℂ} {s : ℝ} {ka : ExprK K} {f : ExprK K → ExprK K}
    (hf : (f ka).allSub = ka.allSub ++ [f ka]) (hka : ∀ t ∈ ka.allSub, GoodSub κ s t) (hn : GoodSub κ s (f ka)) :
    ∀ t ∈ (f ka).allSub, GoodSub κ s t := by
  rw [hf]; intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact hka t h
  · rw [List.mem_singleton.1 h]; exact hn

/-- **The induction.** At a real point where an admissible input is defined, every subterm of its lowering meets
`GoodSub`, for either embedding. -/
theorem lower_good (κ : K →+* ℂ) (ι : K) (hκ : κ ι * κ ι = -1) (s : ℝ) :
    ∀ (e : DExpr) (k : ExprK K), lowerQ ι e = some k → AdmQ e = true → e.DefinedAt (fun _ => 0) s →
      ∀ t ∈ k.allSub, GoodSub κ s t := by
  intro e
  induction e with
  | x => intro k hk _ _; simp only [lowerQ, Option.some.injEq] at hk; subst hk
         intro t ht; simp only [ExprK.allSub, List.mem_singleton] at ht; subst ht; trivial
  | rat q => intro k hk _ _; simp only [lowerQ, Option.some.injEq] at hk; subst hk
             intro t ht; simp only [ExprK.allSub, List.mem_singleton] at ht; subst ht; trivial
  | add a b iha ihb | mul a b iha ihb =>
    intro k hk hadm hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, kb, hkb, rfl⟩ := hk
    simp only [AdmQ, Bool.and_eq_true] at hadm
    have h1 := iha ka hka hadm.1 hs.1
    have h2 := ihb kb hkb hadm.2 hs.2
    intro t ht
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at ht
    rcases ht with (h | h) | h
    · exact h1 t h
    · exact h2 t h
    · subst h; trivial
  | neg a ih =>
    intro k hk hadm hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    exact good_unary (f := ExprK.neg) rfl (ih ka hka hadm hs) trivial
  | inv a ih =>
    intro k hk hadm hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    have ea := (lowerQ_real κ ι hκ a ka hka s hs.1).2.self_of_nhds
    refine good_unary (f := ExprK.inv) rfl (ih ka hka hadm hs.1) ?_
    show cvalP κ ka s ≠ 0
    rw [ea]; exact Complex.ofReal_ne_zero.2 hs.2
  | zpow a n ih =>
    intro k hk hadm hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    have ea := (lowerQ_real κ ι hκ a ka hka s hs.1).2.self_of_nhds
    refine good_unary (f := fun b => ExprK.zpow b n) rfl (ih ka hka hadm hs.1) ?_
    show n < 0 → cvalP κ ka s ≠ 0
    intro hn
    rw [ea]
    rcases hs.2 with h | h
    · exact absurd hn (not_lt.2 h)
    · exact Complex.ofReal_ne_zero.2 h
  | exp a ih =>
    intro k hk hadm hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    have ea := (lowerQ_real κ ι hκ a ka hka s hs).2
    refine good_unary (f := ExprK.exp) rfl (ih ka hka hadm hs) ?_
    intro h
    exact real_mem h (by filter_upwards [ea] with t ht; rw [ht]; simp)
  | log a ih =>
    intro k hk hadm hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    obtain ⟨ha, ea⟩ := lowerQ_real κ ι hκ a ka hka s hs.1
    have h0 : cvalP κ ka s = (a.val (fun _ => 0) s : ℂ) := ea.self_of_nhds
    have hU := ev_real_of_analytic ha (U := {w : ℂ | 0 < w.re}) (isOpen_lt continuous_const Complex.continuous_re)
      (by simp [h0, hs.2])
    have hpos : ∀ᶠ t : ℝ in 𝓝 s, ∃ v : ℝ, 0 < v ∧ cvalP κ ka t = v := by
      filter_upwards [hU, ea] with t h1 h2
      exact ⟨_, by simpa [h2] using h1, h2⟩
    refine good_unary (f := ExprK.log) rfl (ih ka hka hadm hs.1) ⟨ha, ?_, fun h => ?_⟩
    · rw [h0]; exact Complex.ofReal_mem_slitPlane.2 hs.2
    · refine real_mem h ?_
      filter_upwards [hpos] with t ⟨v, hv, hv'⟩
      simp only [hv', ← Complex.ofReal_log hv.le, Complex.ofReal_im]
  | sin a ih | cos a ih =>
    intro k hk hadm hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    simp only [AdmQ, Bool.and_eq_true, Option.isSome_iff_exists] at hadm
    obtain ⟨⟨q, hq⟩, hadm⟩ := hadm
    obtain ⟨g1, g2⟩ := trig_mem κ ι hκ a ka q hq s (lowerQ_real κ ι hκ a ka hka s hs).2
    first
      | exact good_sinQ κ ι hκ s ka (ih ka hka hadm hs) g1 g2
      | exact good_cosQ κ ι s ka (ih ka hka hadm hs) g1 g2
  | arctan a ih =>
    intro k hk hadm hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    simp only [AdmQ, Bool.and_eq_true, beq_iff_eq] at hadm
    obtain ⟨hadm, h0⟩ := hadm
    obtain ⟨ha, ea⟩ := lowerQ_real κ ι hκ a ka hka s hs
    obtain ⟨hA, hA0⟩ := val0_spec (fun _ => 0) a 0 h0
    have hc := kappa_iota κ ι hκ
    have hneg : (-κ ι = Complex.I ∨ -κ ι = -Complex.I) := by rcases hc with h | h <;> simp [h]
    have IH := ih ka hka hadm hs
    have g1 := good_log_one_add κ s (-κ ι) hneg ka _ hA (by exact_mod_cast hA0) ha ea
      (.add (.cst 1) (.neg (.mul (.cst ι) ka))) (fun z => by simp only [cvalP, map_one]; ring)
    have g2 := good_log_one_add κ s (κ ι) hc ka _ hA (by exact_mod_cast hA0) ha ea
      (.add (.cst 1) (.mul (.cst ι) ka)) (fun z => by simp [cvalP])
    simp only [atanQ, ExprK.allSub, List.forall_mem_append, List.forall_mem_singleton]
    repeat' apply And.intro
    all_goals first
      | exact IH | exact g1 | exact g2 | exact g1.1 | exact g1.2.1 | exact g1.2.2 | exact g2.1 | exact g2.2.1
      | exact g2.2.2 | trivial
  | tan a ih | cot a ih | sec a ih | csc a ih =>
    intro k hk hadm hs
    simp only [lowerQ, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hk
    obtain ⟨ka, hka, rfl⟩ := hk
    simp only [AdmQ, Bool.and_eq_true, Option.isSome_iff_exists] at hadm
    obtain ⟨⟨q, hq⟩, hadm⟩ := hadm
    obtain ⟨ha, ea⟩ := lowerQ_real κ ι hκ a ka hka s hs.1
    obtain ⟨g1, g2⟩ := trig_mem κ ι hκ a ka q hq s ea
    have IH := ih ka hka hadm hs.1
    have hS := good_sinQ κ ι hκ s ka IH g1 g2
    have hC := good_cosQ κ ι s ka IH g1 g2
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

/-- From `GoodSub` on every subterm to `KHypsκ` with the principal branches and `acDom s`. -/
theorem khyps_of_good (κ : K →+* ℂ) (s : ℝ) (k : ExprK K) (hg : ∀ t ∈ k.allSub, GoodSub κ s t) :
    KHypsκ κ k s (LprinK κ) (acDom s) := by
  have hg' : ∀ t ∈ k.subterms, GoodSub κ s t := fun t ht => hg t (mem_subtermsG.1 ht)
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

/-- **QI-NV (the integrand's layer; option (a)).** For an answer that ran on an admissible input, at every real point
where the input is defined, the principal branches and some domain meet `KHypsκ` for the lowered input, for either
embedding. -/
theorem runQ_khyps_exist (pr : ExprK KI → RebaseW KI) (e : DExpr) (k : ExprK KI) (hk : lowerQ ιI e = some k)
    (hadm : AdmQ e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o) (r : RischResultK o.T o.top)
    (hr : runQ PE ιI pr e = .ran k' rc o h r)
    (κ : KI →+* ℂ) (hκ : κ ιI * κ ιI = -1) (s : ℝ) (hs : e.DefinedAt (fun _ => 0) s) :
    ∃ D : ExpDomain (s : ℂ), KHypsκ κ k s (LprinK κ) D :=
  ⟨acDom s, khyps_of_good κ s k (lower_good κ ιI hκ s e k hk hadm hs)⟩

/-- **QI-NE (the headline for `notElementary`; option (a)).** On any real set `J` containing a point `s` where an
admissible input is defined, no function elementary on `J` has the integrand as derivative on `J` (`f` any analytic
function agreeing with the real integrand near `s`). No embedding appears. -/
theorem runQ_notElementary_on (pr : ExprK KI → RebaseW KI) (e : DExpr) (hadm : AdmQ e = true)
    (k' : ExprK KI) (rc : RepCertK) (o : RepOutK KI) (h : repOfK k' rc = .ok o)
    (hr : runQ PE ιI pr e = .ran k' rc o h .notElementary) {J : Set ℝ} {s : ℝ} (hs : s ∈ J)
    (hdef : e.DefinedAt (fun _ => 0) s) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f s)
    (hfe : ∀ᶠ t : ℝ in 𝓝 s, f t = (e.val (fun _ => 0) t : ℂ)) :
    ¬ ∃ F : ℂ → ℂ, ElementaryOn J F ∧ ∀ t ∈ J, ∀ᶠ z in 𝓝 (t : ℂ), deriv F z = f z := by
  obtain ⟨k, hk, -⟩ := runQ_ran hr
  obtain ⟨κ⟩ := emb_nonempty
  have hκ : κ ιI * κ ιI = -1 := by rw [← map_mul, ιI_mul_ιI, map_neg, map_one]
  obtain ⟨D, hkh⟩ := runQ_khyps_exist pr e k hk hadm k' rc o h _ hr κ hκ s hdef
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

end Risch.Analytic.QI
