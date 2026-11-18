import Risch.Analytic.ComplexReal

/-!
# ADR 0040 stages A3e and A3d: the trig class is defined in `cS r` (A3-D), and NV-T's definedness

Signed off by the lead (2026-11-18) as ADR 0040 draft v3 (statements: Appendix A, sections
`TrigDefined` and `NVT`). A3-D was a goal with an argument in the draft; it is proved here.

* `linK_good`: a linear form `linK a = (c, b)` is defined, with value and `cval` `σC c·z + σC b`.
* `good_of_nf`: strong induction on the size of a subterm `s` of `e` with `nf q A s ≠ none`: `s` is
  defined in `(σI r, cS r)` at `X r`, `cval s` is analytic at `r`, and the value is its germ.
  Trig nodes `exp(linK a)` land in D-C1 through `iqx_mem`; radical nodes `exp(c·log A)` through
  `log_good` (positivity of `A` at `r`, the sharp condition: `neg_not_mem_Pc`) and `exp_good`.
* **A3-D** `toTrig_defined`, and its instance `eEll_defined_eval` (entry 205, every real `r`).
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch.Build Risch.M2I Risch.Trig

theorem σC_apply (c : QI) : σC c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by
  simp [σC, QuadraticAlgebra.lift_apply_apply, Rat.smul_def]

theorem σI_apply (r : ℝ) (c : QI) : σI r c = algebraMap ℂ (M (r : ℂ)) (σC c) := by
  simp [σI, σC, QuadraticAlgebra.lift_apply_apply, Rat.smul_def]

theorem σC_injective : Function.Injective σC := σC.injective

/-- A constant reads as the constant germ. -/
theorem algebraMap_eq_mk (r : ℝ) (w : ℂ) :
    algebraMap ℂ (M (r : ℂ)) w = mk (r : ℂ) (fun _ => w) (MeromorphicAt.const w _) := rfl

/-- **Linear forms.** `linK a = (c, b)`: `a` is defined at `X r` in `(σI r, cS r)`, and its value
and its `cval` are `σC c · z + σC b`. -/
theorem linK_good (r : ℝ) : ∀ (a : ExprK QI) (c b : QI), linK a = some (c, b) →
    a.Defined (σI r) (cS r) (X (r : ℂ)) ∧
      cval a = (fun z => σC c * z + σC b) ∧
      a.eval (σI r) (cS r) (X (r : ℂ)) =
        algebraMap ℂ (M (r : ℂ)) (σC c) * X (r : ℂ) + algebraMap ℂ (M (r : ℂ)) (σC b) := by
  intro a
  induction a with
  | x =>
    intro c b h
    simp only [linK, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨trivial, funext fun z => by simp [cval], by simp [ExprK.eval]⟩
  | cst c' =>
    intro c b h
    simp only [linK, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨trivial, funext fun z => by simp [cval], by simp [ExprK.eval, σI_apply]⟩
  | add a₁ a₂ ih₁ ih₂ =>
    intro c b h
    cases h₁ : linK a₁ with
    | none => simp [linK, h₁] at h
    | some p₁ =>
      cases h₂ : linK a₂ with
      | none => simp [linK, h₁, h₂] at h
      | some p₂ =>
        simp only [linK, h₁, h₂, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
          Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨d₁, c₁, e₁⟩ := ih₁ p₁.1 p₁.2 h₁
        obtain ⟨d₂, c₂, e₂⟩ := ih₂ p₂.1 p₂.2 h₂
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨⟨d₁, d₂⟩, funext fun z => ?_, ?_⟩
        · simp only [cval, c₁, c₂, map_add]; ring
        · simp only [ExprK.eval, e₁, e₂, map_add]; ring
  | neg a₁ ih₁ =>
    intro c b h
    cases h₁ : linK a₁ with
    | none => simp [linK, h₁] at h
    | some p₁ =>
      simp only [linK, h₁, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨d₁, c₁, e₁⟩ := ih₁ p₁.1 p₁.2 h₁
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨d₁, funext fun z => ?_, ?_⟩
      · simp only [cval, c₁, map_neg]; ring
      · simp only [ExprK.eval, e₁, map_neg]; ring
  | mul a₁ a₂ ih₁ ih₂ =>
    intro c b h
    cases h₁ : linK a₁ with
    | none => simp [linK, h₁] at h
    | some p₁ =>
      cases h₂ : linK a₂ with
      | none => simp [linK, h₁, h₂] at h
      | some p₂ =>
        obtain ⟨d₁, c₁, e₁⟩ := ih₁ p₁.1 p₁.2 h₁
        obtain ⟨d₂, c₂, e₂⟩ := ih₂ p₂.1 p₂.2 h₂
        simp only [linK, h₁, h₂, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
        by_cases hz₁ : p₁.1 = 0
        · simp only [hz₁, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨⟨d₁, d₂⟩, funext fun z => ?_, ?_⟩
          · simp only [cval, c₁, c₂, hz₁, map_mul, map_zero]; ring
          · simp only [ExprK.eval, e₁, e₂, hz₁, map_mul, map_zero]; ring
        · by_cases hz₂ : p₂.1 = 0
          · simp only [hz₁, hz₂, ite_false, ite_true, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨⟨d₁, d₂⟩, funext fun z => ?_, ?_⟩
            · simp only [cval, c₁, c₂, hz₂, map_mul, map_zero]; ring
            · simp only [ExprK.eval, e₁, e₂, hz₂, map_mul, map_zero]; ring
          · simp [hz₁, hz₂] at h
  | inv a₁ ih₁ =>
    intro c b h
    cases h₁ : linK a₁ with
    | none => simp [linK, h₁] at h
    | some p₁ =>
      obtain ⟨d₁, c₁, e₁⟩ := ih₁ p₁.1 p₁.2 h₁
      simp only [linK, h₁, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at h
      by_cases hz : p₁.1 = 0 ∧ p₁.2 ≠ 0
      · simp only [hz, ne_eq, not_false_eq_true, and_self, ite_true, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hb : σC p₁.2 ≠ 0 := by
          rw [ne_eq, map_eq_zero_iff σC σC_injective]; exact hz.2
        have hev : a₁.eval (σI r) (cS r) (X (r : ℂ)) = algebraMap ℂ (M (r : ℂ)) (σC p₁.2) := by
          rw [e₁, hz.1]; simp
        refine ⟨⟨d₁, ?_⟩, funext fun z => ?_, ?_⟩
        · rw [hev]; simpa using hb
        · simp [cval, c₁, hz.1, map_inv₀]
        · simp [ExprK.eval, hev, map_inv₀]
      · simp [hz] at h
  | zpow a₁ k _ => intro c b h; simp [linK] at h
  | exp a₁ _ => intro c b h; simp [linK] at h
  | log a₁ _ => intro c b h; simp [linK] at h

/-- What A3-D asks of one subterm: defined, `cval` analytic at `r`, value its germ. -/
def GoodAt (r : ℝ) (s : ExprK QI) : Prop :=
  s.Defined (σI r) (cS r) (X (r : ℂ)) ∧ ∃ hF : AnalyticAt ℂ (cval s) r,
    s.eval (σI r) (cS r) (X (r : ℂ)) = mk (r : ℂ) (cval s) hF.meromorphicAt

theorem sub_of_child {e s c : ExprK QI} (hs : s ∈ e.subterms) (hc : c ∈ s.allSub) :
    c ∈ e.subterms := by
  rw [ExprK.mem_subterms] at *; exact ExprK.allSub_trans hc hs


/-- `exp` of a germ real on the real axis near `r`. -/
theorem exp_good {r : ℝ} {b : ExprK QI} (hb : GoodAt r b)
    (hre : ∀ᶠ t : ℝ in 𝓝 r, (cval b t).im = 0) : GoodAt r (.exp b) := by
  obtain ⟨db, hF, eb⟩ := hb
  have hmem : mk (r : ℂ) (cval b) hF.meromorphicAt ∈ Cset r := real_mem hF hre
  refine ⟨⟨db, ?_⟩, hF.cexp, ?_⟩
  · show b.eval (σI r) (cS r) (X (r : ℂ)) ∈ Cset r
    rw [eb]; exact hmem
  · show Ec r (b.eval (σI r) (cS r) (X (r : ℂ))) = _
    rw [eb, Ec_mk hF hmem]; rfl

/-- `log` of a germ real on the real axis near `r` and positive at `r`; its `log` is real there. -/
theorem log_good {r : ℝ} {A : ExprK QI} (hA : GoodAt r A)
    (hlog : (∀ᶠ t : ℝ in 𝓝 r, (cval A t).im = 0) ∧ 0 < (cval A r).re) :
    GoodAt r (.log A) ∧ ∀ᶠ t : ℝ in 𝓝 r, (cval (.log A) t).im = 0 := by
  obtain ⟨dA, hF, eA⟩ := hA
  obtain ⟨hre, hpos⟩ := hlog
  have hslit : cval A r ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (.inl hpos)
  have hL : AnalyticAt ℂ (fun z => Complex.log (cval A z)) r := hF.clog hslit
  have hposn : ∀ᶠ t : ℝ in 𝓝 r, 0 < (cval A t).re := by
    have hc : ContinuousAt (fun t : ℝ => (cval A t).re) r :=
      Complex.continuous_re.continuousAt.comp
        (hF.continuousAt.comp Complex.continuous_ofReal.continuousAt)
    exact hc.eventually (lt_mem_nhds hpos)
  have hLre : ∀ᶠ t : ℝ in 𝓝 r, (Complex.log (cval A t)).im = 0 := by
    filter_upwards [hre, hposn] with t h1 h2
    have : cval A t = (((cval A t).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h1])
    rw [this, ← Complex.ofReal_log h2.le]; exact Complex.ofReal_im _
  have hLmem : mk (r : ℂ) _ hL.meromorphicAt ∈ Cset r := real_mem hL hLre
  have hFne : ∀ᶠ z in 𝓝 (r : ℂ), cval A z ≠ 0 :=
    hF.continuousAt.eventually_ne (Complex.slitPlane_ne_zero hslit)
  have hEL : Ec r (mk (r : ℂ) _ hL.meromorphicAt) = mk (r : ℂ) (cval A) hF.meromorphicAt := by
    rw [Ec_mk hL hLmem, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hFne] with z hz
    simp [Complex.exp_log hz]
  refine ⟨⟨⟨dA, ?_⟩, hL, ?_⟩, hLre⟩
  · show A.eval (σI r) (cS r) (X (r : ℂ)) ∈ Pc r
    rw [eA, ← hEL]; exact mem_Pc hLmem
  · show Lgc r (A.eval (σI r) (cS r) (X (r : ℂ))) = _
    rw [eA, ← hEL, Lgc_E hLmem]; rfl

/-- A radical node's exponent `c'·log A` (`c'` real) is good and real near `r`, in either
order of the product. -/
theorem rad_good {r : ℝ} {A : ExprK QI} (hA : GoodAt r A)
    (hlog : (∀ᶠ t : ℝ in 𝓝 r, (cval A t).im = 0) ∧ 0 < (cval A r).re) {c' : QI}
    (hc' : c'.im = 0) :
    GoodAt r (.exp (.mul (.cst c') (.log A))) ∧ GoodAt r (.exp (.mul (.log A) (.cst c'))) := by
  obtain ⟨⟨dL, hL, eL⟩, hLre⟩ := log_good hA hlog
  have hσ : σC c' = (c'.re : ℂ) := by rw [σC_apply, hc']; simp
  have hcst : GoodAt r (.cst c') := ⟨trivial, analyticAt_const, by
    show σI r c' = _; rw [σI_apply]; rfl⟩
  obtain ⟨-, hC, eC⟩ := hcst
  have hre1 : ∀ᶠ t : ℝ in 𝓝 r, (cval (.mul (.cst c') (.log A)) t).im = 0 := by
    filter_upwards [hLre] with t ht
    simp only [cval] at ht ⊢
    rw [hσ, Complex.mul_im]; simp [ht]
  have hre2 : ∀ᶠ t : ℝ in 𝓝 r, (cval (.mul (.log A) (.cst c')) t).im = 0 := by
    filter_upwards [hLre] with t ht
    simp only [cval] at ht ⊢
    rw [hσ, Complex.mul_im]; simp [ht]
  refine ⟨exp_good ⟨⟨trivial, dL⟩, hC.mul hL, ?_⟩ hre1, exp_good ⟨⟨dL, trivial⟩, hL.mul hC, ?_⟩ hre2⟩
  · show ExprK.eval (σI r) (cS r) (X (r : ℂ)) (.cst c') *
      ExprK.eval (σI r) (cS r) (X (r : ℂ)) (.log A) = _
    rw [eC, eL, mk_mul]; rfl
  · show ExprK.eval (σI r) (cS r) (X (r : ℂ)) (.log A) *
      ExprK.eval (σI r) (cS r) (X (r : ℂ)) (.cst c') = _
    rw [eC, eL, mk_mul]; rfl

/-- **The induction of A3-D.** -/
theorem good_of_nf (e : ExprK QI) (q : ℚ) (A : ExprK QI) (r : ℝ)
    (hAnf : ∀ s ∈ e.subterms, ∀ c a, radNodeK? s = some (c, a) → a = A → nf q A A ≠ none)
    (hlog : ∀ a, ExprK.log a ∈ e.subterms →
      (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0) ∧ 0 < (cval a r).re)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a r ≠ 0) :
    ∀ n, ∀ s, s.size = n → s ∈ e.subterms → nf q A s ≠ none → GoodAt r s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro s hsz hs hnf
  -- children are smaller and are subterms
  have child : ∀ c, c ∈ s.allSub → c.size < s.size → c.size < n := fun c _ h => hsz ▸ h
  cases s with
  | x => simp [nf] at hnf
  | log a => simp [nf] at hnf
  | cst c =>
    refine ⟨trivial, analyticAt_const, ?_⟩
    show σI r c = _
    rw [σI_apply]; rfl
  | add a b =>
    have hna : nf q A a ≠ none := by intro h; simp [nf, h] at hnf
    have hnb : nf q A b ≠ none := by intro h; simp [nf, h] at hnf
    obtain ⟨da, ha, ea⟩ := ih a.size (by rw [← hsz]; simp [ExprK.size]) a rfl
      (sub_of_child hs (by simp [ExprK.allSub, ExprK.mem_allSub_self])) hna
    obtain ⟨db, hb, eb⟩ := ih b.size (by rw [← hsz]; simp [ExprK.size]) b rfl
      (sub_of_child hs (by simp [ExprK.allSub, ExprK.mem_allSub_self])) hnb
    exact ⟨⟨da, db⟩, ha.add hb, by simp only [ExprK.eval, ea, eb, mk_add]; rfl⟩
  | mul a b =>
    have hna : nf q A a ≠ none := by intro h; simp [nf, h] at hnf
    have hnb : nf q A b ≠ none := by intro h; simp [nf, h] at hnf
    obtain ⟨da, ha, ea⟩ := ih a.size (by rw [← hsz]; simp [ExprK.size]) a rfl
      (sub_of_child hs (by simp [ExprK.allSub, ExprK.mem_allSub_self])) hna
    obtain ⟨db, hb, eb⟩ := ih b.size (by rw [← hsz]; simp [ExprK.size]) b rfl
      (sub_of_child hs (by simp [ExprK.allSub, ExprK.mem_allSub_self])) hnb
    exact ⟨⟨da, db⟩, ha.mul hb, by simp only [ExprK.eval, ea, eb, mk_mul]; rfl⟩
  | neg a =>
    have hna : nf q A a ≠ none := by intro h; simp [nf, h] at hnf
    obtain ⟨da, ha, ea⟩ := ih a.size (by rw [← hsz]; simp [ExprK.size]) a rfl
      (sub_of_child hs (by simp [ExprK.allSub, ExprK.mem_allSub_self])) hna
    exact ⟨da, ha.neg, by simp only [ExprK.eval, ea, mk_neg]; rfl⟩
  | inv a =>
    have hna : nf q A a ≠ none := by intro h; simp [nf, h] at hnf
    obtain ⟨da, ha, ea⟩ := ih a.size (by rw [← hsz]; simp [ExprK.size]) a rfl
      (sub_of_child hs (by simp [ExprK.allSub, ExprK.mem_allSub_self])) hna
    have h0 : cval a r ≠ 0 := hnz a (List.mem_filterMap.2 ⟨.inv a, hs, rfl⟩)
    refine ⟨⟨da, ?_⟩, ha.inv h0, ?_⟩
    · rw [ea]; exact mk_ne_zero _ ha h0
    · simp only [ExprK.eval, ea]; exact mk_inv _ ha h0
  | zpow a k =>
    have hna : nf q A a ≠ none := by intro h; simp [nf, h] at hnf
    obtain ⟨da, ha, ea⟩ := ih a.size (by rw [← hsz]; simp [ExprK.size]) a rfl
      (sub_of_child hs (by simp [ExprK.allSub, ExprK.mem_allSub_self])) hna
    have h0 : k < 0 → cval a r ≠ 0 := fun hk =>
      hnz a (List.mem_filterMap.2 ⟨.zpow a k, hs, by simp [hk]⟩)
    have hk : 0 ≤ k ∨ cval a r ≠ 0 := by
      by_cases hk : k < 0
      · exact .inr (h0 hk)
      · exact .inl (by omega)
    obtain ⟨hFk, ek⟩ := mk_zpow ha k hk
    refine ⟨⟨da, fun hk' => ?_⟩, hFk, ?_⟩
    · rw [ea]; exact mk_ne_zero _ ha (hk.resolve_left (by omega))
    · simp only [ExprK.eval, ea]; exact ek
  | exp b =>
    have hsub : ∀ c, c ∈ (ExprK.exp b).allSub → c ∈ e.subterms := fun c hc => sub_of_child hs hc
    cases ht : trigNode? (ExprK.exp b) with
    | some rr =>
      obtain ⟨c, hl, hre⟩ : ∃ c : QI, linK b = some (c, 0) ∧ c.re = 0 := by
        simp only [trigNode?] at ht
        cases hl : linK b with
        | none => simp [hl] at ht
        | some p =>
          simp only [hl, Option.bind_eq_bind, Option.bind_some] at ht
          split_ifs at ht with hc
          exact ⟨p.1, by rw [← hc.1], hc.2.1⟩
      obtain ⟨db, cb, eb⟩ := linK_good r b c 0 hl
      have hσc : σC c = (c.im : ℂ) * Complex.I := by rw [σC_apply, hre]; simp
      have hF : AnalyticAt ℂ (cval b) r := by
        rw [cb]; exact (analyticAt_const.mul analyticAt_id).add analyticAt_const
      have ev : b.eval (σI r) (cS r) (X (r : ℂ)) = mk (r : ℂ) (cval b) hF.meromorphicAt := by
        rw [eb, algebraMap_eq_mk, algebraMap_eq_mk, X, mk_mul, mk_add, mk_eq_mk]
        exact Eventually.of_forall fun z => by simp [cb]
      have hmem : mk (r : ℂ) (cval b) hF.meromorphicAt ∈ Cset r := by
        have h := iqx_mem (r := r) (c.im : ℝ) 0
        convert h using 1
        rw [mk_eq_mk]
        exact Eventually.of_forall fun z => by simp [cb, hσc]; ring
      refine ⟨⟨db, ?_⟩, hF.cexp, ?_⟩
      · show b.eval (σI r) (cS r) (X (r : ℂ)) ∈ Cset r
        rw [ev]; exact hmem
      · show Ec r (b.eval (σI r) (cS r) (X (r : ℂ))) = _
        rw [ev, Ec_mk hF hmem]; rfl
    | none =>
      cases hr : radNodeK? (ExprK.exp b) with
      | none => simp [nf, ht, hr] at hnf
      | some p =>
        obtain ⟨c, a⟩ := p
        have haA : a = A := by
          by_contra hne; apply hnf; simp [nf, ht, hr, hne]
        subst haA
        have shape : ∃ c' : QI, c'.im = 0 ∧
            (b = .mul (.cst c') (.log a) ∨ b = .mul (.log a) (.cst c')) := by
          cases b
          all_goals try (simp [radNodeK?] at hr; done)
          rename_i b1 b2
          cases b1 <;> cases b2
          all_goals try (simp [radNodeK?] at hr; done)
          all_goals simp [radNodeK?] at hr
          · obtain ⟨⟨h1, -⟩, -, rfl⟩ := hr; exact ⟨_, h1, .inl rfl⟩
          · obtain ⟨⟨h1, -⟩, -, rfl⟩ := hr; exact ⟨_, h1, .inr rfl⟩
        obtain ⟨c', hc', hb⟩ := shape
        have hAnf' : nf q a a ≠ none := hAnf _ hs c a hr rfl
        rcases hb with rfl | rfl
        · have hA := ih a.size (by rw [← hsz]; simp [ExprK.size]; omega) a rfl
            (hsub a (by simp [ExprK.allSub, ExprK.mem_allSub_self])) hAnf'
          exact (rad_good hA (hlog a (hsub _ (by simp [ExprK.allSub]))) hc').1
        · have hA := ih a.size (by rw [← hsz]; simp [ExprK.size]; omega) a rfl
            (hsub a (by simp [ExprK.allSub, ExprK.mem_allSub_self])) hAnf'
          exact (rad_good hA (hlog a (hsub _ (by simp [ExprK.allSub]))) hc').2

/-- **A3-D** (ADR 0040; proved here by `good_of_nf`). Every `toTrig`-accepted `e` is defined in `(σI r, cS r)` at `X r` at
every real `r` where each `log` node's argument is real on the real axis near `r` and positive at
`r` (a real-valued integrand) and each inverted subterm is nonzero at `r` (in `cval`), and its
value is the germ of `cval e`. So every exponent and logarithm the
trig route produces lies in D-C1 there. *Argument (from `toTrig`'s definition):* `nf` admits only
trig nodes `exp(linK a)` with `linK a = (c, 0)`, `c.re = 0`, `c.im ∈ ℚ` (value `i·c.im·X`, in
D-C1 by `iqx_mem`) and radical nodes `exp(γ·log A)` (`γ ∈ ℚ`) with one radicand `A`, a trig
polynomial, real on `ℝ` near `r` by hypothesis; with `A(r) > 0` it is positive near `r`, so
`log ∘ A` is real there (`real_mem`) and `Lgc_E` gives its logarithm; `γ·log A` is real. `nf`
rejects every other `exp`, every other `log`, and `x` outside a trig node. *Sharp:* with
`A(r) < 0` (entries 192, 197, 206, 211) the conclusion fails (`neg_not_mem_Pc`).

*The reality hypothesis excludes no accepted input* (re-review L-1): for `toTrig e ≠ none`,
`realQ ∘ toT` makes `A(u(t)) ∈ ℚ(t)` with `|u| = 1` on `ℝ`, so `A` is real on `ℝ`. It is kept as a
hypothesis only to keep A3e free of the Möbius change (a lemma for it is A4's); the sharp
condition on coverage is the positivity at `r`. -/
theorem toTrig_defined (e : ExprK QI) (hp : toTrig e ≠ none) (r : ℝ)
    (hlog : ∀ a, ExprK.log a ∈ e.subterms →
      (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0) ∧ 0 < (cval a r).re)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a r ≠ 0) :
    e.Defined (σI r) (cS r) (X (r : ℂ)) ∧ ∃ hF : AnalyticAt ℂ (cval e) r,
      e.eval (σI r) (cS r) (X (r : ℂ)) = mk (r : ℂ) (cval e) hF.meromorphicAt := by
  obtain ⟨q, hq⟩ : ∃ q, chooseQ (trigRs e) = some q := by
    cases h : chooseQ (trigRs e) with
    | none => exact absurd (by simp [toTrig, h]) hp
    | some q => exact ⟨q, rfl⟩
  have hnfe : nf q ((radicandK e).getD (.cst 1)) e ≠ none := by
    intro h; apply hp; simp [toTrig, hq, h]
  have hrad : ∀ a0, radicandK e = some a0 → nf q a0 a0 ≠ none := by
    intro a0 ha0 h; apply hp; simp [toTrig, hq, ha0, h]
  have hAnf : ∀ s ∈ e.subterms, ∀ c a, radNodeK? s = some (c, a) → a = (radicandK e).getD (.cst 1) →
      nf q ((radicandK e).getD (.cst 1)) ((radicandK e).getD (.cst 1)) ≠ none := by
    intro s hs c a hr _
    obtain ⟨a0, ha0⟩ : ∃ a0, radicandK e = some a0 := by
      unfold radicandK
      cases hl : e.subterms.filterMap radNodeK? with
      | nil =>
        have := List.mem_filterMap.2 ⟨s, hs, hr⟩
        rw [hl] at this; simp at this
      | cons x xs => exact ⟨x.2, by simp⟩
    rw [ha0]; exact hrad a0 ha0
  exact good_of_nf e q _ r hAnf hlog hnz _ e rfl
    (ExprK.mem_subterms.2 (ExprK.mem_allSub_self e)) hnfe

/-- **NV-T, definedness and value (the case of A3-D at entry 205; re-review M-1(b)).** At every
real `r`, `eEll` is defined in `cS r` and its value is the germ of `ellF`: `toTrig_defined` with
`eEll_toTrig`, `eEll_hlog`, `eEll_hnz`, and `cval_eEll`. -/
theorem eEll_defined_eval (r : ℝ) :
    eEll.Defined (σI r) (cS r) (X (r : ℂ)) ∧
      eEll.eval (σI r) (cS r) (X (r : ℂ)) = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt := by
  obtain ⟨hdef, hF, hev⟩ := toTrig_defined eEll eEll_toTrig r (eEll_hlog r) (eEll_hnz r)
  refine ⟨hdef, hev.trans ?_⟩
  rw [mk_eq_mk]
  exact Eventually.of_forall fun z => by rw [cval_eEll]

end Risch.Analytic
