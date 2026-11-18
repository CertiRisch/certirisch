import Risch.Analytic.TrigGerm

/-!
# ADR 0040 stage A3b: the trig route's `notElementary` in every germ structure (A3-T2)

Signed off by the lead (2026-11-18) as ADR 0040 draft v3 (statements: Appendix A, sections
`TransferTrig`, `TrigDefined` and `NVT`). A3-T2 and `eEll_hmod` were goals with plans in the draft;
they are proved here.

* `valFieldK`, `valFieldK_stable`, `restrict_evalK`, `valFieldK_model`: `Risch/Trig/Model.lean`'s
  values-field model over `ExprK ℚ(i)` (constants read by `σ`, restricted to the values field
  because constants are `C`: `σ_mem`); `restrictExpLog` is reused as it is.
* **A3-T2** `routeTrig3_notElementary_germ`: W10c on the values field, then T4, T5, T6.
* **A3-T2r** `routeTrig3_notElementary_real`: A3-D plus A3-T2 at real points.
* **NV-T** `ell_germ_not_elementary`: its instance at entry 205 (`hv` a hypothesis, decision L3).
* **R4 (205)** `eEll_hmod` (`routeTrig3_no_flip`'s `hmod` on the values field of `eEll` in
  `M r`, `C := ℂ`) and `eEll_no_flip`.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential
open Risch.Build Risch.M2I Risch.Trig Risch.Route

universe u

section ModelK

variable {N : Type u} [Field N] [Differential N] {C : Type u} [Field C] [Algebra C N]

variable (C) in
/-- The values field `C(X, values of e's subterms)` of an `ExprK ℚ(i)`. -/
def valFieldK (σ : QI →+* N) (S : ExpLog N) (X : N) (e : ExprK QI) : IntermediateField C N :=
  IntermediateField.adjoin C (insert X {y | ∃ s ∈ e.subterms, y = s.eval σ S X})

lemma mem_valFieldK_X (σ : QI →+* N) (S : ExpLog N) (X : N) (e : ExprK QI) :
    X ∈ valFieldK C σ S X e :=
  IntermediateField.subset_adjoin C _ (Set.mem_insert _ _)

lemma mem_valFieldK_sub (σ : QI →+* N) (S : ExpLog N) (X : N) {e s : ExprK QI}
    (hs : s ∈ e.subterms) : s.eval σ S X ∈ valFieldK C σ S X e :=
  IntermediateField.subset_adjoin C _ (Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩)

lemma subK_trans {s a e : ExprK QI} (hs : s ∈ a.subterms) (ha : a ∈ e.subterms) :
    s ∈ e.subterms := by
  rw [ExprK.mem_subterms] at *
  exact ExprK.allSub_trans hs ha

lemma selfK (e : ExprK QI) : e ∈ e.subterms := ExprK.mem_subterms.2 (ExprK.mem_allSub_self e)

lemma subK_add_left {s a b : ExprK QI} (h : s ∈ a.subterms) : s ∈ (ExprK.add a b).subterms :=
  ExprK.mem_subterms_add.mpr (Or.inr (Or.inl h))
lemma subK_add_right {s a b : ExprK QI} (h : s ∈ b.subterms) : s ∈ (ExprK.add a b).subterms :=
  ExprK.mem_subterms_add.mpr (Or.inr (Or.inr h))
lemma subK_mul_left {s a b : ExprK QI} (h : s ∈ a.subterms) : s ∈ (ExprK.mul a b).subterms :=
  ExprK.mem_subterms_mul.mpr (Or.inr (Or.inl h))
lemma subK_mul_right {s a b : ExprK QI} (h : s ∈ b.subterms) : s ∈ (ExprK.mul a b).subterms :=
  ExprK.mem_subterms_mul.mpr (Or.inr (Or.inr h))
lemma subK_unary {s a : ExprK QI} {f : ExprK QI → ExprK QI} (hf : (f a).allSub = a.allSub ++ [f a])
    (h : s ∈ a.subterms) : s ∈ (f a).subterms :=
  (ExprK.mem_subterms_unary hf).mpr (Or.inr h)

/-- The values field is `D`-stable (`Risch/Trig/Model.lean`'s `valField_stable` over `ExprK`). -/
theorem valFieldK_stable (hconst : ∀ c : C, (algebraMap C N c)′ = 0) (σ : QI →+* N)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog N) (X : N)
    (hX : X′ = 1) (e : ExprK QI) (hdef : e.Defined σ S X) :
    ∀ z ∈ valFieldK C σ S X e, z′ ∈ valFieldK C σ S X e := by
  set F := valFieldK C σ S X e with hFdef
  let G : IntermediateField C N :=
    { carrier := {x | x ∈ F ∧ x′ ∈ F}
      mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, by
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        exact add_mem (mul_mem ha hb') (mul_mem hb ha')⟩
      add_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨add_mem ha hb, by
        rw [Derivation.map_add]
        exact add_mem ha' hb'⟩
      algebraMap_mem' := fun a => ⟨IntermediateField.algebraMap_mem _ a, by
        rw [hconst]; exact F.zero_mem⟩
      inv_mem' := fun x ⟨hx, hx'⟩ => ⟨inv_mem hx, by
        rw [Derivation.leibniz_inv, smul_eq_mul]
        exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) hx'⟩ }
  have hloc := (ExprK.defined_iff σ S X e).mp hdef
  have hval : ∀ s : ExprK QI, s ∈ e.subterms → s.eval σ S X ∈ G := by
    intro s
    induction s with
    | x =>
      intro _
      refine ⟨mem_valFieldK_X σ S X e, ?_⟩
      change X′ ∈ F
      rw [hX]; exact F.one_mem
    | cst c =>
      intro hs
      refine ⟨mem_valFieldK_sub σ S X hs, ?_⟩
      change (σ c)′ ∈ F
      rw [hσ]; exact F.zero_mem
    | add a b iha ihb =>
      intro hs
      exact G.add_mem (iha (subK_trans (subK_add_left (selfK a)) hs))
        (ihb (subK_trans (subK_add_right (selfK b)) hs))
    | mul a b iha ihb =>
      intro hs
      exact G.mul_mem (iha (subK_trans (subK_mul_left (selfK a)) hs))
        (ihb (subK_trans (subK_mul_right (selfK b)) hs))
    | neg a ih =>
      intro hs
      exact G.neg_mem (ih (subK_trans (subK_unary (f := .neg) rfl (selfK a)) hs))
    | inv a ih =>
      intro hs
      exact G.inv_mem (ih (subK_trans (subK_unary (f := .inv) rfl (selfK a)) hs))
    | zpow a k ih =>
      intro hs
      exact zpow_mem (ih (subK_trans (subK_unary (f := (.zpow · k)) rfl (selfK a)) hs)) k
    | exp a ih =>
      intro hs
      have ha := ih (subK_trans (subK_unary (f := .exp) rfl (selfK a)) hs)
      have hA : a.eval σ S X ∈ S.A := hloc _ hs
      refine ⟨mem_valFieldK_sub σ S X hs, ?_⟩
      change (S.E (a.eval σ S X))′ ∈ F
      rw [S.deriv_E _ hA]
      exact F.mul_mem ha.2 (mem_valFieldK_sub σ S X hs)
    | log a ih =>
      intro hs
      have ha := ih (subK_trans (subK_unary (f := .log) rfl (selfK a)) hs)
      have hP : a.eval σ S X ∈ S.P := hloc _ hs
      refine ⟨mem_valFieldK_sub σ S X hs, ?_⟩
      change (S.Lg (a.eval σ S X))′ ∈ F
      rw [S.deriv_Lg hP]
      exact F.div_mem ha.2 ha.1
  have hle : F ≤ G := IntermediateField.adjoin_le_iff.mpr (by
    rintro z (hz | ⟨s, hs, rfl⟩)
    · rw [hz]; exact ⟨mem_valFieldK_X σ S X e, by rw [hX]; exact F.one_mem⟩
    · exact hval s hs)
  exact fun z hz => (hle hz).2

/-- An `ExprK` whose subterm values lie in `F` reads the same in the restricted structure, with
the constants read by `σ` restricted to `F`. -/
theorem restrict_evalK (σ : QI →+* N) (S : ExpLog N) (F : IntermediateField C N)
    (hF : ∀ z ∈ F, z′ ∈ F) (hσF : ∀ c, σ c ∈ F) (X : F) :
    ∀ s : ExprK QI, s.Defined σ S X → (∀ s' ∈ s.subterms, s'.eval σ S X ∈ F) →
    (letI := restrictDifferential F hF
     s.Defined (σ.codRestrict F hσF) (restrictExpLog S F hF) X ∧
       ((s.eval (σ.codRestrict F hσF) (restrictExpLog S F hF) X : F) : N) = s.eval σ S X) := by
  let _ := restrictDifferential F hF
  intro s
  induction s with
  | x => intro _ _; exact ⟨trivial, rfl⟩
  | cst c => intro _ _; exact ⟨trivial, rfl⟩
  | add a b iha ihb =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := iha hd.1 fun s' hs' => hm s' (subK_add_left hs')
    obtain ⟨hb, hb'⟩ := ihb hd.2 fun s' hs' => hm s' (subK_add_right hs')
    exact ⟨⟨ha, hb⟩, by simp only [ExprK.eval, IntermediateField.coe_add, ha', hb']⟩
  | mul a b iha ihb =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := iha hd.1 fun s' hs' => hm s' (subK_mul_left hs')
    obtain ⟨hb, hb'⟩ := ihb hd.2 fun s' hs' => hm s' (subK_mul_right hs')
    exact ⟨⟨ha, hb⟩, by simp only [ExprK.eval, IntermediateField.coe_mul, ha', hb']⟩
  | neg a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd fun s' hs' => hm s' (subK_unary (f := .neg) rfl hs')
    exact ⟨ha, by simp only [ExprK.eval, IntermediateField.coe_neg, ha']⟩
  | inv a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (subK_unary (f := .inv) rfl hs')
    refine ⟨⟨ha, fun h0 => hd.2 ?_⟩, by simp only [ExprK.eval, IntermediateField.coe_inv, ha']⟩
    rw [← ha', h0]; rfl
  | zpow a k ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (subK_unary (f := (.zpow · k)) rfl hs')
    refine ⟨⟨ha, fun hk h0 => hd.2 hk ?_⟩, ?_⟩
    · rw [← ha', h0]; rfl
    · have := map_zpow₀ F.val (a.eval (σ.codRestrict F hσF) (restrictExpLog S F hF) X) k
      simp only [ExprK.eval]
      exact this.trans (congrArg (· ^ k) ha')
  | exp a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (subK_unary (f := .exp) rfl hs')
    have hE : S.E ((a.eval (σ.codRestrict F hσF) (restrictExpLog S F hF) X : F) : N) ∈ F := by
      rw [ha']; exact hm _ (selfK _)
    refine ⟨⟨ha, ?_, hE⟩, ?_⟩
    · rw [ha']; exact hd.2
    · change ((restrictExpLog S F hF).E _ : N) = S.E (a.eval σ S X)
      rw [restrictExpLog_E S F hF _ hE, ha']
  | log a ih =>
    intro hd hm
    obtain ⟨ha, ha'⟩ := ih hd.1 fun s' hs' => hm s' (subK_unary (f := .log) rfl hs')
    have hL : S.Lg ((a.eval (σ.codRestrict F hσF) (restrictExpLog S F hF) X : F) : N) ∈ F := by
      rw [ha']; exact hm _ (selfK _)
    refine ⟨⟨ha, ?_, hL⟩, ?_⟩
    · rw [ha']; exact hd.2
    · change ((restrictExpLog S F hF).Lg _ : N) = S.Lg (a.eval σ S X)
      rw [restrictExpLog_Lg S F hF _ hL, ha']

/-- A subterm of a defined `ExprK` is defined. -/
lemma definedK_of_mem_subterms {σ : QI →+* N} {S : ExpLog N} {X : N} {e s : ExprK QI}
    (hdef : e.Defined σ S X) (hs : s ∈ e.subterms) : s.Defined σ S X :=
  (ExprK.defined_iff σ S X s).mpr fun s' hs' =>
    (ExprK.defined_iff σ S X e).mp hdef s' (subK_trans hs' hs)

/-- Constants read by `σ` lie in every intermediate field when the constants of `N` are `C`. -/
lemma σ_mem (hC : ∀ y : N, y′ = 0 → y ∈ (algebraMap C N).range) (σ : QI →+* N)
    (hσ : ∀ c : QI, (σ c)′ = 0) (F : IntermediateField C N) (c : QI) : σ c ∈ F := by
  obtain ⟨w, hw⟩ := hC _ (hσ c)
  rw [← hw]; exact F.algebraMap_mem w

/-- **The model on the values field (`ExprK`):** with the restricted derivation, structure and
constants map, `F` satisfies W10c's hypotheses for `e` at `X`, and `e`'s value there is its
value in `N`. -/
theorem valFieldK_model (hconst : ∀ c : C, (algebraMap C N c)′ = 0)
    (hC : ∀ y : N, y′ = 0 → y ∈ (algebraMap C N).range) (σ : QI →+* N)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog N) (X : N) (hX : X′ = 1)
    (e : ExprK QI) (hdef : e.Defined σ S X) :
    letI := restrictDifferential (valFieldK C σ S X e)
      (valFieldK_stable hconst σ hσ S X hX e hdef)
    let F := valFieldK C σ S X e
    let σF : QI →+* F := σ.codRestrict F (σ_mem hC σ hσ F)
    let SF := restrictExpLog S F (valFieldK_stable hconst σ hσ S X hX e hdef)
    let XF : F := ⟨X, mem_valFieldK_X σ S X e⟩
    (∀ c : C, (algebraMap C F c)′ = 0) ∧
    (∀ y : F, y′ = 0 → y ∈ (algebraMap C F).range) ∧
    (∀ c : QI, (σF c)′ = 0) ∧ XF′ = 1 ∧
    IntermediateField.adjoin C (insert XF {y | ∃ s ∈ e.subterms, y = s.eval σF SF XF}) = ⊤ ∧
    e.Defined σF SF XF ∧ ((e.eval σF SF XF : F) : N) = e.eval σ S X := by
  set F := valFieldK C σ S X e with hFdef
  set hF := valFieldK_stable hconst σ hσ S X hX e hdef
  let _ := restrictDifferential F hF
  intro F' σF SF XF
  have hev : ∀ s ∈ e.subterms, s.Defined σF SF XF ∧ ((s.eval σF SF XF : F) : N) = s.eval σ S X :=
    fun s hs => restrict_evalK σ S F hF (σ_mem hC σ hσ F) XF s (definedK_of_mem_subterms hdef hs)
      fun s' hs' => mem_valFieldK_sub σ S X (subK_trans hs' hs)
  refine ⟨fun c => Subtype.ext (hconst c), fun y hy => ?_, fun c => Subtype.ext (hσ c),
    Subtype.ext hX, ?_, hev e (selfK e)⟩
  · obtain ⟨c, hc⟩ := hC y (congrArg Subtype.val hy)
    exact ⟨c, Subtype.ext hc⟩
  · apply top_le_iff.mp
    intro z _
    have hle : F ≤ (IntermediateField.adjoin C
        (insert XF {y | ∃ s ∈ e.subterms, y = s.eval σF SF XF})).map F.val := by
      rw [IntermediateField.adjoin_map]
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro w (hw | ⟨s, hs, rfl⟩)
      · exact IntermediateField.subset_adjoin C _ ⟨XF, Set.mem_insert _ _, hw.symm⟩
      · exact IntermediateField.subset_adjoin C _
          ⟨s.eval σF SF XF, Set.mem_insert_of_mem _ ⟨s, hs, rfl⟩, (hev s hs).2⟩
    obtain ⟨w, hw, hwz⟩ := hle z.2
    have : w = z := Subtype.ext hwz
    rw [← this]; exact hw

end ModelK


/-- The constants of `M z₀` as a `RingHom.range` (ADR 0037's `constants`). -/
theorem constants_range (z₀ : ℂ) (y : M z₀) (hy : y′ = 0) : y ∈ (algebraMap ℂ (M z₀)).range := by
  obtain ⟨c, hc⟩ := constants z₀ y hy
  exact ⟨c, hc⟩

/-! ## A3-T2: the trig route's `notElementary` in every germ structure -/

/-- **A3-T2.** If `routeTrig3` answers `notElementary` on `e`, then in every exp/log structure on
every germ field `M z₀` in which `e` is defined at `X z₀` (constants read by any `σ` into the
constants), no elementary germ is an antiderivative of `e`'s value. `K` := the values
field `ℂ(X, values of e's subterms)` (`valFieldK_model`, an `ExprK` copy of
`Risch/Trig/Model.lean`'s `valField_stable`/`valField_model`, with `restrictExpLog` reused as it
is); W10c (`routeTrig3_notElementary`) on `K` gives `¬ HasElementaryIntegralAnyConstants K`; then
T4 (`not_elemOver_of_formal`), T5 (`elemOver_mono`) and T6 (`ratZ_le_of_deriv_one`, `X ∈ K`). -/
theorem routeTrig3_notElementary_germ (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hv : (routeTrig3 pr pr2 e).verdict = some false) (z₀ : ℂ) (σ : QI →+* M z₀)
    (hσ : ∀ c : QI, (σ c)′ = 0) (S : ExpLog (M z₀)) (hdef : e.Defined σ S (X z₀)) :
    ¬ ∃ g : M z₀, IsElementaryGerm z₀ g ∧ g′ = e.eval σ S (X z₀) := by
  have hF := valFieldK_stable (C := ℂ) (const_deriv z₀) σ hσ S (X z₀) (X_deriv z₀) e hdef
  obtain ⟨hcF, hCF, hσF, hXF, hgenF, hdefF, hevF⟩ :=
    valFieldK_model (C := ℂ) (const_deriv z₀) (constants_range z₀) σ hσ S (X z₀) (X_deriv z₀) e
      hdef
  let _ := restrictDifferential (valFieldK ℂ σ S (X z₀) e) hF
  have hnot := routeTrig3_notElementary (C := ℂ) pr pr2 e hcF hCF _ hσF _ _ hXF hgenF hdefF hv
  rintro ⟨g, hg, hg'⟩
  refine not_elemOver_of_formal (valFieldK ℂ σ S (X z₀) e) hF _ hnot ⟨g, ?_, ?_⟩
  · exact elemOver_mono (ratZ_le_of_deriv_one _ (mem_valFieldK_X σ S (X z₀) e) (X_deriv z₀)) hg
  · rw [hg', hevF]

/-! ## A3-T2 at real points (A3-T2r) -/

/-- `routeTrig3` gives a verdict only through `toTrig`. -/
theorem toTrig_ne_none_of_verdict {pr : Producers} {pr2 : Producers2} {e : ExprK QI} {b : Bool}
    (hv : (routeTrig3 pr pr2 e).verdict = some b) : toTrig e ≠ none := by
  intro h
  unfold routeTrig3 at hv
  split at hv
  · simp [TrigRouted3.verdict] at hv
  · simp_all

/-- `σI r`'s constants are constants (they are algebraic over `ℚ`). -/
theorem σI_const (r : ℝ) (c : QI) : (σI r c)′ = 0 :=
  Risch.deriv_eq_zero_of_isAlgebraic ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom _)

/-- **A3-T2 at real points (A3b corollary; re-review L-1).** If `routeTrig3` answers
`notElementary` on `e`, then at every real `r` where each `log` node's argument is real on the real
axis near `r` and positive at `r` and each inverted subterm is nonzero at `r` (A3-D's hypotheses,
computed by `cval` from `e`), `cval e` is analytic at `r` and **no elementary germ at `r` is an
antiderivative of it**. The trig route's analogue of A3-H; proved from A3-D and A3-T2. -/
theorem routeTrig3_notElementary_real (pr : Producers) (pr2 : Producers2) (e : ExprK QI)
    (hv : (routeTrig3 pr pr2 e).verdict = some false) (r : ℝ)
    (hlog : ∀ a, ExprK.log a ∈ e.subterms →
      (∀ᶠ t : ℝ in 𝓝 r, (cval a t).im = 0) ∧ 0 < (cval a r).re)
    (hnz : ∀ a, ExprK.Cond.nonzero a ∈ e.conditions → cval a r ≠ 0) :
    ∃ hF : AnalyticAt ℂ (cval e) r, ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) (cval e) hF.meromorphicAt := by
  obtain ⟨hdef, hF, hev⟩ := toTrig_defined e (toTrig_ne_none_of_verdict hv) r hlog hnz
  refine ⟨hF, ?_⟩
  rw [← hev]
  exact routeTrig3_notElementary_germ pr pr2 e hv r (σI r) (σI_const r) (cS r) hdef

/-! ## NV-T and ADR 0022's R4 for entry 205 -/

/-- **NV-T.** If `routeTrig3` answers `notElementary` on `(1 + cos²x)^{−1/2}`, then at **every**
real `r` no elementary germ is an antiderivative of `exp(−½·log(1 + cos² z))`: the instance of
`routeTrig3_notElementary_real` at `eEll` (re-review L-1). The verdict is
`#guard`-checked in `Test/RouteNorm03.lean` (entry 205; `eEll` is that entry's `eK`,
`TestsA3.eEll_eq_eK205`); its
kernel proof does not fit `Test/`'s budgets (probe: killed at 101 s, 19.9 GB), so `hv` stays a
hypothesis (as A1's NV1 kept `hg` until `gaussian_risch`). -/
theorem ell_germ_not_elementary (pr : Producers) (pr2 : Producers2)
    (hv : (routeTrig3 pr pr2 eEll).verdict = some false) (r : ℝ) :
    ¬ ∃ g : M (r : ℂ), IsElementaryGerm (r : ℂ) g ∧
      g′ = mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt := by
  obtain ⟨hF, h⟩ := routeTrig3_notElementary_real pr pr2 eEll hv r (eEll_hlog r) (eEll_hnz r)
  have e : mk (r : ℂ) (cval eEll) hF.meromorphicAt =
      mk (r : ℂ) ellF (ellF_analytic r).meromorphicAt :=
    (mk_eq_mk _ _ _).2 (Eventually.of_forall fun z => by rw [cval_eEll])
  rwa [e] at h

/-- **L-3 (A3b goal): ADR 0022's `hmod` for entry 205.** A model in the shape that
`routeTrig3_no_flip` asks for: `L` := the values field of `eEll` in `M r` (the `ExprK` copy of
`Risch/Trig/Model.lean`'s `valField_model`, A3b), `C := ℂ`, `σ := σI r`, `S :=` `cS r` restricted.
This, not `eEll_defined_eval` (definedness in `M r`, where `hgen` fails), is what closes ADR 0022's
R4 for entry 205. -/
theorem eEll_hmod (r : ℝ) : ∃ (L : Type) (_ : Field L) (_ : Differential L) (_ : Algebra ℂ L)
    (σ : QI →+* L) (S : ExpLog L) (X : L),
    (∀ c : ℂ, (algebraMap ℂ L c)′ = 0) ∧ (∀ y : L, y′ = 0 → y ∈ (algebraMap ℂ L).range) ∧
    (∀ c : QI, (σ c)′ = 0) ∧ X′ = 1 ∧
    IntermediateField.adjoin ℂ (insert X {y | ∃ s ∈ eEll.subterms, y = s.eval σ S X}) = ⊤ ∧
    eEll.Defined σ S X := by
  obtain ⟨hcF, hCF, hσF, hXF, hgenF, hdefF, -⟩ :=
    valFieldK_model (C := ℂ) (const_deriv (r : ℂ)) (constants_range (r : ℂ)) (σI r) (σI_const r)
      (cS r) (X (r : ℂ)) (X_deriv (r : ℂ)) eEll (eEll_defined_eval r).1
  exact ⟨_, _, _, _, _, _, _, hcF, hCF, hσF, hXF, hgenF, hdefF⟩

/-- **R4 for entry 205 (from the goal):** no two producer choices make `routeTrig3` answer
`integral` and `notElementary` on `(1 + cos²x)^{−1/2}`. -/
theorem eEll_no_flip (pr pr' : Producers) (pr2 pr2' : Producers2) :
    ¬ ((routeTrig3 pr pr2 eEll).verdict = some true ∧ (routeTrig3 pr' pr2' eEll).verdict = some false) :=
  routeTrig3_no_flip (C := ℂ) pr pr' pr2 pr2' eEll (eEll_hmod 0)


end Risch.Analytic
