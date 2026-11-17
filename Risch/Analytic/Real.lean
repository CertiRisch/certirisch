import Risch.Analytic.Germ
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Risch.Build.Expr
import Risch.Interval.Eval
import Risch.Const.Sound

/-!
# ADR 0037 D-R and A2-H: ADR 0026's `integral` answers as statements about real functions

* `realS r`: the real exp/log structure (ADR 0008 D2's laws) on the real germ field `M r`: `A` the
  germs analytic at `r`, `P` those positive at `r`, `E = Real.exp ∘ ·`, `Lg = Real.log ∘ ·`.
* `bridge`: if every subterm's own condition of `e` holds in ADR 0026's real reading at `r`, then
  `e` is defined in `realS r` at `X r`, and its value is the germ of `t ↦ realValAt t e`, which is
  analytic at `r`.
* `hasDerivAt_of_formal`: an identity `e = G′` proved in every char-0 exp/log structure with
  `X′ = 1`, plus the real readings of `e`'s and `G`'s conditions at `r`, gives
  `HasDerivAt (realValAt · G) (realValAt r e) r`.
* **A2-H** `integrateC_hasDerivAt`: if `integrateC e G x₀` answers `integral` with precision `p`,
  then `G′ = e` as real functions at every `r` with `|r − x₀| ≤ 2^{-p}` (KC8, then KC3 in
  `realS r`, then `hasDerivAt_of_formal`). This discharges ADR 0026's follow-up F1 in pointwise form
  (ADR 0037 decision D1).

Signed off by the lead (2026-11-17, ADR 0037 stage A2): the definitions `Aset`, `Aₛ`, `Pₛ`, `Eₛ`,
`Lgₛ`, `realS`, `RealLocal` and the statement A2-H.
-/

open Filter Topology

noncomputable section

namespace Risch.Analytic

open scoped Differential

/-! ## The real exp/log structure at a point -/

section RealS

open Risch.Build Risch.Interval

variable (r : ℝ)

def Aset : Set (M r) := {a | ∃ f : ℝ → ℝ, ∃ hf : AnalyticAt ℝ f r, a = mk r f hf.meromorphicAt}

def Aₛ : AddSubgroup (M r) where
  carrier := Aset r
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, rfl⟩

def Pₛ : Set (M r) :=
  {p | ∃ f : ℝ → ℝ, ∃ hf : AnalyticAt ℝ f r, 0 < f r ∧ p = mk r f hf.meromorphicAt}

open Classical in
def Eₛ (a : M r) : M r :=
  if h : a ∈ Aset r then
    mk r (Real.exp ∘ h.choose) (analyticAt_rexp.comp h.choose_spec.choose).meromorphicAt
  else 0

open Classical in
def Lgₛ (p : M r) : M r :=
  if h : p ∈ Pₛ r then
    mk r (Real.log ∘ h.choose)
      ((analyticAt_log h.choose_spec.choose_spec.1).comp h.choose_spec.choose).meromorphicAt
  else 0

theorem Eₛ_mk {f : ℝ → ℝ} (hf : AnalyticAt ℝ f r) :
    Eₛ r (mk r f hf.meromorphicAt) = mk r (Real.exp ∘ f) (analyticAt_rexp.comp hf).meromorphicAt := by
  have hm : mk r f hf.meromorphicAt ∈ Aset r := ⟨f, hf, rfl⟩
  rw [Eₛ, dif_pos hm, mk_eq_mk]
  have := (mk_eq_mk r _ _).1 hm.choose_spec.choose_spec.symm
  filter_upwards [this] with z hz
  simp [hz]

theorem Lgₛ_mk {f : ℝ → ℝ} (hf : AnalyticAt ℝ f r) (hpos : 0 < f r) :
    Lgₛ r (mk r f hf.meromorphicAt) =
      mk r (Real.log ∘ f) ((analyticAt_log hpos).comp hf).meromorphicAt := by
  have hm : mk r f hf.meromorphicAt ∈ Pₛ r := ⟨f, hf, hpos, rfl⟩
  rw [Lgₛ, dif_pos hm, mk_eq_mk]
  have := (mk_eq_mk r _ _).1 hm.choose_spec.choose_spec.2.symm
  filter_upwards [this] with z hz
  exact congrArg Real.log hz

/-- **The real exp/log structure on the germ field at `r`** (ADR 0008 D2's laws). -/
def realS : ExpLog (M r) where
  A := Aₛ r
  P := Pₛ r
  E := Eₛ r
  Lg := Lgₛ r
  P_ne_zero := by
    rintro _ ⟨f, hf, hpos, rfl⟩
    exact mk_ne_zero r hf hpos.ne'
  E_mem := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Eₛ_mk r hf]
    exact ⟨_, analyticAt_rexp.comp hf, Real.exp_pos _, rfl⟩
  Lg_mem := by
    rintro _ ⟨f, hf, hpos, rfl⟩
    rw [Lgₛ_mk r hf hpos]
    exact ⟨_, (analyticAt_log hpos).comp hf, rfl⟩
  E_add := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
    rw [mk_add, Eₛ_mk r (hf.add hg), Eₛ_mk r hf, Eₛ_mk r hg, mk_mul, mk_eq_mk]
    exact Eventually.of_forall fun z => by simp [Real.exp_add]
  E_Lg := by
    rintro _ ⟨f, hf, hpos, rfl⟩
    rw [Lgₛ_mk r hf hpos, Eₛ_mk r ((analyticAt_log hpos).comp hf), mk_eq_mk]
    have : ∀ᶠ z in 𝓝 r, 0 < f z := continuousAt_const.eventually_lt hf.continuousAt hpos
    filter_upwards [nhdsWithin_le_nhds this] with z hz
    simp [Real.exp_log hz]
  Lg_E := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Eₛ_mk r hf, Lgₛ_mk r (analyticAt_rexp.comp hf) (Real.exp_pos _), mk_eq_mk]
    exact Eventually.of_forall fun z => by simp
  deriv_E := by
    rintro _ ⟨f, hf, rfl⟩
    rw [Eₛ_mk r hf, deriv_mk, deriv_mk, mk_mul, mk_eq_mk]
    filter_upwards [nhdsWithin_le_nhds hf.eventually_analyticAt] with z hz
    have := hz.differentiableAt.hasDerivAt.exp
    simp only [Function.comp_def, Pi.mul_apply]
    rw [this.deriv, mul_comm]

/-! ## The bridge from ADR 0026's real reading -/

/-- A subterm's own condition holds in the real reading at `r`. -/
def RealLocal (s : Expr) : Prop := ∀ c, Expr.condOf s = some c → c.RealHoldsAt r

theorem bridge : ∀ e : Expr, (∀ s ∈ e.subterms, RealLocal r s) →
    e.Defined (realS r) (X r) ∧ ∃ ha : AnalyticAt ℝ (fun t => realValAt t e) r,
      e.eval (realS r) (X r) = mk r _ ha.meromorphicAt
  | .x, _ => ⟨trivial, analyticAt_id, rfl⟩
  | .rat q, _ => by
    refine ⟨trivial, analyticAt_const, ?_⟩
    show ((q : M r)) = _
    rw [← map_ratCast (algebraMap ℝ (M r))]
    rfl
  | .add a b, h => by
    obtain ⟨da, ha, ea⟩ := bridge a fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inl hs)))
    obtain ⟨db, hb, eb⟩ := bridge b fun s hs => h s (Expr.mem_subterms_add.2 (.inr (.inr hs)))
    exact ⟨⟨da, db⟩, ha.add hb, by simp only [Expr.eval, ea, eb, mk_add]; rfl⟩
  | .mul a b, h => by
    obtain ⟨da, ha, ea⟩ := bridge a fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inl hs)))
    obtain ⟨db, hb, eb⟩ := bridge b fun s hs => h s (Expr.mem_subterms_mul.2 (.inr (.inr hs)))
    exact ⟨⟨da, db⟩, ha.mul hb, by simp only [Expr.eval, ea, eb, mk_mul]; rfl⟩
  | .neg a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.neg) rfl).2 (.inr hs))
    exact ⟨da, ha.neg, by simp only [Expr.eval, ea, mk_neg]; rfl⟩
  | .inv a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inr hs))
    have h0 : realValAt r a ≠ 0 :=
      h _ ((Expr.mem_subterms_unary (f := Expr.inv) rfl).2 (.inl rfl)) _ rfl
    refine ⟨⟨da, ?_⟩, ha.fun_inv h0, ?_⟩
    · show a.eval (realS r) (X r) ≠ 0
      rw [ea]; exact mk_ne_zero r ha h0
    · simp only [Expr.eval, ea]
      rw [mk_inv r ha h0]; rfl
  | .zpow a k, h => by
    obtain ⟨da, ha, ea⟩ := bridge a fun s hs =>
      h s ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inr hs))
    have h0 : k < 0 → realValAt r a ≠ 0 := fun hk =>
      h _ ((Expr.mem_subterms_unary (f := fun a => Expr.zpow a k) rfl).2 (.inl rfl))
        (.nonzero a) (by simp [Expr.condOf, hk])
    refine ⟨⟨da, fun hk => ?_⟩, ?_⟩
    · show a.eval (realS r) (X r) ≠ 0
      rw [ea]; exact mk_ne_zero r ha (h0 hk)
    · rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · refine ⟨by simpa [realValAt] using ha.fun_pow n, ?_⟩
        simp only [Expr.eval, ea, zpow_natCast, mk_pow]; rfl
      · rcases Nat.eq_zero_or_pos n with rfl | hn
        · refine ⟨by simpa [realValAt] using (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => (1 : ℝ)) r), ?_⟩
          simp only [Expr.eval, Int.natCast_zero, neg_zero, zpow_zero]; rfl
        · have h0' := h0 (by omega)
          have hp : AnalyticAt ℝ (fun t => realValAt t a ^ n) r := ha.fun_pow n
          have hp0 : realValAt r a ^ n ≠ 0 := pow_ne_zero n h0'
          refine ⟨by simpa [realValAt, zpow_neg, zpow_natCast] using hp.fun_inv hp0, ?_⟩
          simp only [Expr.eval, ea, zpow_neg, zpow_natCast, mk_pow]
          rw [show mk r ((fun t => realValAt t a) ^ n) ((ha.meromorphicAt).pow n) =
            mk r (fun t => realValAt t a ^ n) hp.meromorphicAt from rfl, mk_inv r hp hp0]
          apply (mk_eq_mk r _ _).2
          exact Eventually.of_forall fun z => by simp [realValAt, zpow_neg, zpow_natCast]
  | .exp a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.exp) rfl).2 (.inr hs))
    refine ⟨⟨da, ?_⟩, analyticAt_rexp.comp ha, ?_⟩
    · show a.eval (realS r) (X r) ∈ Aset r
      rw [ea]; exact ⟨_, ha, rfl⟩
    · show Eₛ r (a.eval (realS r) (X r)) = _
      rw [ea, Eₛ_mk r ha]; rfl
  | .log a, h => by
    obtain ⟨da, ha, ea⟩ :=
      bridge a fun s hs => h s ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inr hs))
    have hpos : 0 < realValAt r a :=
      h _ ((Expr.mem_subterms_unary (f := Expr.log) rfl).2 (.inl rfl)) _ rfl
    refine ⟨⟨da, ?_⟩, AnalyticAt.log ha hpos, ?_⟩
    · show a.eval (realS r) (X r) ∈ Pₛ r
      rw [ea]; exact ⟨_, ha, hpos, rfl⟩
    · show Lgₛ r (a.eval (realS r) (X r)) = _
      rw [ea, Lgₛ_mk r ha hpos]; rfl

theorem realLocal_of_conditions {e : Expr} (h : ∀ c ∈ e.conditions, c.RealHoldsAt r) :
    ∀ s ∈ e.subterms, RealLocal r s := by
  intro s hs c hc
  exact h c (by rw [Expr.conditions_eq]; exact List.mem_filterMap.2 ⟨s, hs, hc⟩)

/-- **The transfer (ADR 0026's first instance, in KC3's shape).** A formal identity `e = G′`,
proved in every exp/log structure on every char-0 differential field where `e` and `G` are
defined, gives the real derivative at every point where ADR 0026's real readings of `e`'s and
`G`'s conditions hold. -/
theorem hasDerivAt_of_formal (e G : Expr)
    (hK : ∀ (L : Type) [Field L] [CharZero L] [Differential L] (S : ExpLog L) (X : L), X′ = 1 →
      e.Defined S X → G.Defined S X → e.eval S X = (G.eval S X)′)
    (hr : ∀ c ∈ e.conditions ++ G.conditions, c.RealHoldsAt r) :
    HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by
  obtain ⟨de, he, ee⟩ := bridge r e (realLocal_of_conditions r fun c hc => hr c (by simp [hc]))
  obtain ⟨dG, hG, eG⟩ := bridge r G (realLocal_of_conditions r fun c hc => hr c (by simp [hc]))
  have hid := hK (M r) (realS r) (X r) (X_deriv r) de dG
  rw [ee, eG, deriv_mk, mk_eq_mk] at hid
  have h := eq_of_punctured r he.continuousAt hG.deriv.continuousAt hid
  rw [h]
  exact hG.differentiableAt.hasDerivAt


/-! ## A2 headline: `integrateC`'s answer as a statement about real functions -/

open Risch.Const in
/-- **A2-H.** If `integrateC` answers `integral` with precision `p`, then at every real `r`
within `2^{-p}` of the sample point `x₀`, the real reading of `G` is differentiable with derivative
the real reading of `e`. KC8 (conditions hold at `r`) + KC3 (in the germ structure at `r`) +
`hasDerivAt_of_formal`. -/
theorem integrateC_hasDerivAt (e G : Expr) (x₀ : ℚ) {c : RepCert} {s : St} {hw hid hfam} {p : ℕ}
    {hsample} (hint : integrateC e G x₀ = .integral c s hw hid hfam p hsample) :
    ∀ r : ℝ, |r - x₀| ≤ 1 / 2 ^ p →
      HasDerivAt (fun t => realValAt t G) (realValAt r e) r := by
  intro r hr
  refine hasDerivAt_of_formal r e G (fun L _ _ _ S X hX he hG => ?_)
    (integrateC_sample e G x₀ hint r hr)
  have h := integrateC_sound e G x₀ S X hX he
  rw [hint] at h
  have hc := (Expr.defined_iff_conditions S X G).mp hG
  exact h (fun cd hcd => hc cd (List.mem_filter.mp hcd).1)
    (fun cd hcd => hc cd (List.mem_filter.mp hcd).1)

end RealS

end Risch.Analytic
