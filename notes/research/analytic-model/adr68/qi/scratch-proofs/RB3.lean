
/-! # Scratch: QI-RB v2, part 3: branches from definedness, nonvanishing, and the assembly -/

namespace Risch.Analytic.QI

open Filter Topology
open Risch Risch.M2I Risch.Analytic Risch.Analytic.A6b
open scoped Differential

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [CharZero K]
variable (κ : K →+* ℂ) (z₀ : ℂ) (D : ExpDomain z₀)

/-- Nonvanishing at `z₀` of an inverted argument, through any analytic representative. -/
def NZ (t : ExprK K) : Prop :=
  match t with
  | .inv a => ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D a = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0
  | .zpow a k => k < 0 → ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D a = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0
  | _ => True

open Classical in
/-- The canonical branches: an analytic representative of `D`'s logarithm. -/
def Lc (t : ExprK K) : ℂ → ℂ :=
  if h : ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, mk z₀ f hf.meromorphicAt = D.Lg (evQ κ z₀ D t) then h.choose
  else fun _ => 0

theorem Lg_mem_of_P {p : M z₀} (hp : p ∈ D.P) : D.Lg p ∈ D.A ∧ expAn z₀ (D.Lg p) = p := by
  obtain ⟨a, ha, rfl⟩ := hp
  rw [D.Lg_E ha]; exact ⟨ha, rfl⟩

theorem Lc_spec {t : ExprK K} (hp : evQ κ z₀ D t ∈ D.P) :
    ∃ hf : AnalyticAt ℂ (Lc κ z₀ D t) z₀, mk z₀ (Lc κ z₀ D t) hf.meromorphicAt = D.Lg (evQ κ z₀ D t) := by
  have hex : ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, mk z₀ f hf.meromorphicAt = D.Lg (evQ κ z₀ D t) := by
    obtain ⟨f, hf, e⟩ := D.an _ (Lg_mem_of_P z₀ D hp).1
    exact ⟨f, hf, e.symm⟩
  unfold Lc; rw [dif_pos hex]; exact hex.choose_spec

theorem nz_val {a : ExprK K} {F : ℂ → ℂ} (hF : AnalyticAt ℂ F z₀) (he : evQ κ z₀ D a = mk z₀ F hF.meromorphicAt)
    (h : ∃ f : ℂ → ℂ, ∃ hf : AnalyticAt ℂ f z₀, evQ κ z₀ D a = mk z₀ f hf.meromorphicAt ∧ f z₀ ≠ 0) : F z₀ ≠ 0 := by
  obtain ⟨f, hf, ef, h0⟩ := h
  have := (eq_nhds_of_mk hF hf (he.symm.trans ef)).self_of_nhds
  rw [this]; exact h0

theorem cond_nonzero_mem {e a : ExprK K} (h : ExprK.Cond.nonzero a ∈ e.conditions) :
    ∃ t ∈ e.subterms, t = .inv a ∨ ∃ k, k < 0 ∧ t = .zpow a k := by
  obtain ⟨t, ht, ht'⟩ := List.mem_filterMap.1 h
  refine ⟨t, ht, ?_⟩
  cases t with
  | inv b => cases ht'; exact .inl rfl
  | zpow b k =>
    by_cases hk : k < 0
    · simp [hk] at ht'; subst ht'; exact .inr ⟨k, hk, rfl⟩
    · simp [hk] at ht'
  | _ => simp at ht'

/-- **Branches from definedness.** If `e` is defined in `D`'s structure and its inverted arguments are nonzero at `z₀`,
the canonical branches meet `KHypsκ`, and every subterm's value is the germ of its reading. -/
theorem khyps_of_each (e : ExprK K) (hD : Each (LOK κ z₀ D) e) (hN : Each (NZ κ z₀ D) e) :
    KHypsκ κ e z₀ (Lc κ z₀ D) D ∧ ∀ t ∈ e.subterms, ∃ hF : AnalyticAt ℂ (cvalκ κ (Lc κ z₀ D) t) z₀,
      evQ κ z₀ D t = mk z₀ (cvalκ κ (Lc κ z₀ D) t) hF.meromorphicAt := by
  have R : ∀ t ∈ e.subterms, ∃ hF : AnalyticAt ℂ (cvalκ κ (Lc κ z₀ D) t) z₀,
      evQ κ z₀ D t = mk z₀ (cvalκ κ (Lc κ z₀ D) t) hF.meromorphicAt := by
    intro t
    induction t with
    | x => intro _; exact ⟨analyticAt_id, rfl⟩
    | cst c => intro _; exact ⟨analyticAt_const, rfl⟩
    | add a b iha ihb =>
      intro hs
      obtain ⟨ha, ea⟩ := iha (subG_trans (subG_add_left (selfG a)) hs)
      obtain ⟨hb, eb⟩ := ihb (subG_trans (subG_add_right (selfG b)) hs)
      exact ⟨ha.add hb, by show evQ κ z₀ D a + evQ κ z₀ D b = _; rw [ea, eb, mk_add]; rfl⟩
    | mul a b iha ihb =>
      intro hs
      obtain ⟨ha, ea⟩ := iha (subG_trans (subG_mul_left (selfG a)) hs)
      obtain ⟨hb, eb⟩ := ihb (subG_trans (subG_mul_right (selfG b)) hs)
      exact ⟨ha.mul hb, by show evQ κ z₀ D a * evQ κ z₀ D b = _; rw [ea, eb, mk_mul]; rfl⟩
    | neg a ih =>
      intro hs
      obtain ⟨ha, ea⟩ := ih (subG_trans (subG_unary (f := .neg) rfl (selfG a)) hs)
      exact ⟨ha.neg, by show -evQ κ z₀ D a = _; rw [ea, mk_neg]; rfl⟩
    | inv a ih =>
      intro hs
      obtain ⟨ha, ea⟩ := ih (subG_trans (subG_unary (f := .inv) rfl (selfG a)) hs)
      have h0 := nz_val κ z₀ D ha ea (hN _ hs)
      exact ⟨ha.inv h0, by show (evQ κ z₀ D a)⁻¹ = _; rw [ea]; exact mk_inv _ ha h0⟩
    | zpow a k ih =>
      intro hs
      obtain ⟨ha, ea⟩ := ih (subG_trans (subG_unary (f := (.zpow · k)) rfl (selfG a)) hs)
      have hk : 0 ≤ k ∨ cvalκ κ (Lc κ z₀ D) a z₀ ≠ 0 := by
        by_cases hk : k < 0
        · exact .inr (nz_val κ z₀ D ha ea ((hN _ hs) hk))
        · exact .inl (by omega)
      obtain ⟨hFk, ek⟩ := mk_zpowC ha k hk
      exact ⟨hFk, by show evQ κ z₀ D a ^ k = _; rw [ea]; exact ek⟩
    | exp a ih =>
      intro hs
      obtain ⟨ha, ea⟩ := ih (subG_trans (subG_unary (f := .exp) rfl (selfG a)) hs)
      exact ⟨ha.cexp, by show expAn z₀ (evQ κ z₀ D a) = _; rw [ea, expAn_mk ha]; rfl⟩
    | log a ih =>
      intro hs
      have hP : evQ κ z₀ D a ∈ D.P := hD _ hs
      obtain ⟨hf, ef⟩ := Lc_spec κ z₀ D hP
      exact ⟨hf, by show D.Lg (evQ κ z₀ D a) = _; rw [← ef]; rfl⟩
  refine ⟨⟨fun a ha => ?_, fun a ha => ?_, fun a ha h => ?_, fun a ha h => ?_⟩, R⟩
  · have hs : a ∈ e.subterms := subG_trans (subG_unary (f := .log) rfl (selfG a)) ha
    have hP : evQ κ z₀ D a ∈ D.P := hD _ ha
    obtain ⟨hf, ef⟩ := Lc_spec κ z₀ D hP
    obtain ⟨hFa, ea⟩ := R a hs
    refine ⟨hf, ?_⟩
    have h1 : mk z₀ (Complex.exp ∘ Lc κ z₀ D a) hf.cexp.meromorphicAt =
        mk z₀ (cvalκ κ (Lc κ z₀ D) a) hFa.meromorphicAt := by
      rw [← expAn_mk hf, ef, (Lg_mem_of_P z₀ D hP).2, ea]
    exact eq_nhds_of_mk hf.cexp hFa h1
  · obtain ⟨t, ht, h⟩ := cond_nonzero_mem ha
    rcases h with rfl | ⟨k, hk, rfl⟩
    · obtain ⟨hFa, ea⟩ := R a (subG_trans (subG_unary (f := .inv) rfl (selfG a)) ht)
      exact nz_val κ z₀ D hFa ea (hN _ ht)
    · obtain ⟨hFa, ea⟩ := R a (subG_trans (subG_unary (f := (.zpow · k)) rfl (selfG a)) ht)
      exact nz_val κ z₀ D hFa ea ((hN _ ht) hk)
  · obtain ⟨hFa, ea⟩ := R a (subG_trans (subG_unary (f := .exp) rfl (selfG a)) ha)
    have hA : evQ κ z₀ D a ∈ D.A := hD _ ha
    rw [ea] at hA; exact hA
  · have hP : evQ κ z₀ D a ∈ D.P := hD _ ha
    obtain ⟨hf, ef⟩ := Lc_spec κ z₀ D hP
    rw [ef]; exact (Lg_mem_of_P z₀ D hP).1

end

end Risch.Analytic.QI
