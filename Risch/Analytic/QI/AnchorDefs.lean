import Risch.Analytic.QI.Route

/-!
# ADR 0076 §15 (b′): the anchor

Option (a)'s `AdmQ` anchors A3b's domain at `0`. (b′) moves the anchor to a rational `c`, a checked witness: the
arguments' values at `c` are computed by syntax (`valAt c`), and the statements hold for any `c` that passes, at every
point `s` reachable from `c` (`SegOK`: the trigonometric, arctan and log arguments defined along the segment between `c`
and `s`). At `c = 0` it reduces to `AdmQ` (`admQ_imp_at0`, `segOK_of_admQ`).
-/

set_option autoImplicit false

namespace Risch.Analytic.QI

open Filter Topology
open CompPoly Risch Risch.GC Risch.NumField Risch.S2 Risch.S2b Risch.S2b.E1b Risch.Roots Risch.M2I Risch.Analytic
  Risch.Printed Risch.Trig Risch.Analytic.AC3 Risch.Analytic.A6b Risch.Analytic.AC1

/-! ## QI-D9: the domain at an anchor -/

/-- **QI-D9.** A3b's admissibility with the anchor `c` for `0`. -/
def ImAdmAt (c : ℚ) (r : ℝ) (u : ℝ → ℝ) : Prop := AnalyticOnNhd ℝ u (Set.uIcc (c : ℝ) r) ∧ ∃ β : ℚ, u c = β

theorem ImAdmAt.add {c : ℚ} {r : ℝ} {u v : ℝ → ℝ} (hu : ImAdmAt c r u) (hv : ImAdmAt c r v) : ImAdmAt c r (u + v) := by
  obtain ⟨hu, β, hβ⟩ := hu; obtain ⟨hv, β', hβ'⟩ := hv
  exact ⟨hu.add hv, β + β', by simp [hβ, hβ']⟩

theorem ImAdmAt.neg {c : ℚ} {r : ℝ} {u : ℝ → ℝ} (hu : ImAdmAt c r u) : ImAdmAt c r (-u) := by
  obtain ⟨hu, β, hβ⟩ := hu
  exact ⟨hu.neg, -β, by simp [hβ]⟩

/-- The identity theorem on the segment `[c, r]`: an admissible `u` equal to `k` near `r` is `k` at `c`. -/
theorem ImAdmAt.eq_at_anchor {c : ℚ} {r : ℝ} {u : ℝ → ℝ} (hu : AnalyticOnNhd ℝ u (Set.uIcc (c : ℝ) r)) {k : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 r, u t = k) : u c = k :=
  hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_uIcc
    Set.right_mem_uIcc h Set.left_mem_uIcc

/-- **QI-D9.** Germs at `r` whose imaginary part on the reals near `r` is `ImAdmAt c r`. -/
def CsetAt (c : ℚ) (r : ℝ) : Set (M (r : ℂ)) :=
  {a | ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f r, ∃ u : ℝ → ℝ, ImAdmAt c r u ∧
    (∀ᶠ t : ℝ in 𝓝 r, (f t).im = u t) ∧ a = mk (r : ℂ) f hf.meromorphicAt}

/-- `CsetAt c r` as an additive subgroup. -/
def AcAt (c : ℚ) (r : ℝ) : AddSubgroup (M (r : ℂ)) where
  carrier := CsetAt c r
  add_mem' := by
    rintro _ _ ⟨f, hf, u, hu, hfu, rfl⟩ ⟨g, hg, v, hv, hgv, rfl⟩
    refine ⟨f + g, hf.add hg, u + v, hu.add hv, ?_, rfl⟩
    filter_upwards [hfu, hgv] with t h1 h2
    simp only [Pi.add_apply, Complex.add_im, h1, h2]
  zero_mem' := ⟨fun _ => 0, analyticAt_const, fun _ => ((0 : ℚ) : ℝ),
    ⟨analyticOnNhd_const, 0, rfl⟩, Eventually.of_forall fun _ => by simp, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, u, hu, hfu, rfl⟩
    refine ⟨-f, hf.neg, -u, hu.neg, ?_, rfl⟩
    filter_upwards [hfu] with t h1
    simp only [Pi.neg_apply, Complex.neg_im, h1]

/-- At `c = 0` the domain is A3b's. -/
theorem csetAt_zero (r : ℝ) : CsetAt 0 r = Cset r := by
  ext a; constructor
  · rintro ⟨f, hf, u, ⟨hu, β, hβ⟩, hfu, rfl⟩; exact ⟨f, hf, u, ⟨by simpa using hu, β, by simpa using hβ⟩, hfu, rfl⟩
  · rintro ⟨f, hf, u, ⟨hu, β, hβ⟩, hfu, rfl⟩; exact ⟨f, hf, u, ⟨by simpa using hu, β, by simpa using hβ⟩, hfu, rfl⟩

/-- **QI-D9 `acDomAt c s`**: `exp` is injective on `CsetAt c s` (a germ with `exp = 1` is `2πin`, its imaginary part
`2πn` near `s`, so `2πn` at `c` by the identity theorem, rational, so `n = 0`). -/
def acDomAt (c : ℚ) (s : ℝ) : ExpDomain (s : ℂ) where
  A := AcAt c s
  an := by rintro _ ⟨f, hf, u, hu, hfu, rfl⟩; exact ⟨f, hf, rfl⟩
  inj := by
    rintro _ ⟨f, hf, u, ⟨hu, β, hβ⟩, hfu, rfl⟩ h1
    rw [expAn_mk hf] at h1
    have hz : (1 : M (s : ℂ)) = mk (s : ℂ) (fun _ => (1 : ℂ)) analyticAt_const.meromorphicAt := rfl
    rw [hz, mk_eq_mk] at h1
    have hexp : ∀ᶠ z in 𝓝[≠] (s : ℂ), Complex.exp (f z) = 1 := by
      filter_upwards [h1] with z hz; simpa using hz
    have hr1 : Complex.exp (f s) = 1 := eq_of_punctured (s : ℂ) hf.cexp.continuousAt continuousAt_const hexp
    have hconst : ∀ᶠ z in 𝓝[≠] (s : ℂ), f z = f s := const_of_exp_const hf (by rw [hr1]; exact hexp)
    have hreal : ∀ᶠ t : ℝ in 𝓝 s, u t = (f s).im := by
      filter_upwards [real_near (P := fun z => f z = f s) hconst rfl, hfu] with t h1 h2
      rw [← h2, h1]
    have h0 := ImAdmAt.eq_at_anchor hu hreal
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hr1
    have him : (2 * Real.pi) * n = (β : ℝ) := by
      have := congrArg Complex.im hn
      simp at this
      rw [hβ] at h0
      push_cast at h0 ⊢; linarith
    have hn0 : n = 0 := by
      by_contra hne
      apply irrational_pi
      refine ⟨β / (2 * n), ?_⟩
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast at him ⊢
      field_simp
      linarith
    have hf0 : f s = 0 := by rw [hn, hn0]; simp
    have hz0 : (0 : M (s : ℂ)) = mk (s : ℂ) (fun _ => (0 : ℂ)) analyticAt_const.meromorphicAt := rfl
    rw [hz0, mk_eq_mk]
    filter_upwards [hconst] with z hz; rw [hz, hf0]

/-! ## QI-D9: the anchor's syntax -/

/-- **QI-D9 `valAt c`.** A rational value at `x = c`, by syntax. -/
def valAt (c : ℚ) : DExpr → Option ℚ
  | .x => some c
  | .rat q => some q
  | .add a b => do pure ((← valAt c a) + (← valAt c b))
  | .mul a b => do pure ((← valAt c a) * (← valAt c b))
  | .neg a => do pure (-(← valAt c a))
  | .inv a => do let v ← valAt c a; if v ≠ 0 then some v⁻¹ else none
  | .zpow a k => do let v ← valAt c a; if 0 ≤ k ∨ v ≠ 0 then some (v ^ k) else none
  | .exp a => if valAt c a = some 0 then some 1 else none
  | .log a => if valAt c a = some 1 then some 0 else none
  | .sin a => if valAt c a = some 0 then some 0 else none
  | .cos a => if valAt c a = some 0 then some 1 else none
  | .arctan a => if valAt c a = some 0 then some 0 else none
  | _ => none

/-- **QI-D9 `AdmQAt c`.** Every trigonometric argument has a rational value at `c`, every arctan argument `0`. -/
def AdmQAt (c : ℚ) : DExpr → Bool
  | .x | .rat _ => true
  | .add a b | .mul a b => AdmQAt c a && AdmQAt c b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => AdmQAt c a
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a => (valAt c a).isSome && AdmQAt c a
  | .arctan a => AdmQAt c a && valAt c a == some 0
  | _ => false

/-- The trigonometric and arctan arguments (with their own). Log arguments are not listed: a log's germ condition is
local (its imaginary part is `0` near `s`), and a log inside a listed argument is covered by that argument's
`DefinedAt` (ADR 0076 §15.6: the signed draft listed logs, which made `segOK_of_admQ` false for `log x`). -/
def segArgs : DExpr → List DExpr
  | .add a b | .mul a b => segArgs a ++ segArgs b
  | .neg a | .inv a | .zpow a _ | .exp a | .log a => segArgs a
  | .sin a | .cos a | .tan a | .cot a | .sec a | .csc a | .arctan a => a :: segArgs a
  | _ => []

/-- **QI-D9 `SegOK c s e`** (reachability): every trigonometric and arctan argument of `e` is defined along the segment
between `c` and `s` (logs inside them included, by `DefinedAt`). -/
def SegOK (c : ℚ) (s : ℝ) (e : DExpr) : Prop :=
  ∀ a ∈ segArgs e, ∀ t ∈ Set.uIcc (c : ℝ) s, a.DefinedAt (fun _ => 0) t

/-- `valAt`'s meaning: a value by syntax is the expression's value at `c`, where it is defined. -/
theorem valAt_spec (c : ℚ) : ∀ (a : DExpr) (q : ℚ), valAt c a = some q →
    a.DefinedAt (fun _ => 0) c ∧ a.val (fun _ => 0) c = q := by
  intro a
  induction a with
  | x => intro q h; simp only [valAt, Option.some.injEq] at h; subst h; exact ⟨trivial, by simp [DExpr.val]⟩
  | rat r => intro q h; simp only [valAt, Option.some.injEq] at h; subst h; exact ⟨trivial, by simp [DExpr.val]⟩
  | add a b iha ihb | mul a b iha ihb =>
    intro q h
    simp only [valAt, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, qb, hb, rfl⟩ := h
    obtain ⟨da, va⟩ := iha qa ha; obtain ⟨db, vb⟩ := ihb qb hb
    exact ⟨⟨da, db⟩, by simp [DExpr.val, va, vb]⟩
  | neg a iha =>
    intro q h
    simp only [valAt, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨qa, ha, rfl⟩ := h
    obtain ⟨da, va⟩ := iha qa ha
    exact ⟨da, by simp [DExpr.val, va]⟩
  | inv a iha =>
    intro q h
    simp only [valAt, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨qa, ha, h⟩ := h
    split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨da, va⟩ := iha qa ha
    exact ⟨⟨da, by rw [va]; exact_mod_cast h0⟩, by simp [DExpr.val, va]⟩
  | zpow a k iha =>
    intro q h
    simp only [valAt, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨qa, ha, h⟩ := h
    split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨da, va⟩ := iha qa ha
    refine ⟨⟨da, ?_⟩, by simp [DExpr.val, va]⟩
    rcases h0 with h0 | h0
    · exact .inl h0
    · exact .inr (by rw [va]; exact_mod_cast h0)
  | exp a iha =>
    intro q h; simp only [valAt] at h; split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨da, va⟩ := iha 0 h0
    exact ⟨da, by simp [DExpr.val, va]⟩
  | log a iha =>
    intro q h; simp only [valAt] at h; split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨da, va⟩ := iha 1 h0
    exact ⟨⟨da, by rw [va]; norm_num⟩, by simp [DExpr.val, va]⟩
  | sin a iha | cos a iha | arctan a iha =>
    intro q h; simp only [valAt] at h; split_ifs at h with h0
    simp only [Option.some.injEq] at h; subst h
    obtain ⟨da, va⟩ := iha 0 h0
    exact ⟨da, by simp [DExpr.val, va]⟩
  | _ => intro q h; simp [valAt] at h

/-- `SegOK` passes to the arguments of a node. -/
theorem segOK_sub {c : ℚ} {s : ℝ} {e a : DExpr} (h : SegOK c s e) (ha : ∀ b ∈ segArgs a, b ∈ segArgs e) : SegOK c s a :=
  fun b hb t ht => h b (ha b hb) t ht

/-- Where an expression of the fragment is defined, its value is real-analytic (QI-L's complex reading, restricted). -/
theorem analyticAt_val_of_lower {K : Type} [Field K] [DecidableEq K] [CharZero K] (κ : K →+* ℂ) (ι : K)
    (hκ : κ ι * κ ι = -1) (a : DExpr) (ka : ExprK K) (hka : lowerQ ι a = some ka) (t : ℝ)
    (ht : a.DefinedAt (fun _ => 0) t) : AnalyticAt ℝ (fun t => a.val (fun _ => 0) t) t := by
  obtain ⟨hF, eF⟩ := lowerQ_real κ ι hκ a ka hka t ht
  have hR : AnalyticAt ℝ (fun t : ℝ => (cvalP κ ka (t : ℂ)).re) t :=
    (Complex.reCLM.analyticAt _).comp (hF.restrictScalars.comp (Complex.ofRealCLM.analyticAt _))
  refine hR.congr ?_
  filter_upwards [eF] with t' h; simp [h]

end Risch.Analytic.QI
