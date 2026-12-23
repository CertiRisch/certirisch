
/-! # Scratch: QI-KB `kbridgeκ` (AC-1's A4-K with the embedding as a parameter) -/

namespace Risch.Analytic.QI

open Filter Topology
open Risch Risch.M2I Risch.Analytic
open scoped Differential

variable {K : Type} [Field K] [DecidableEq K]

theorem mem_insG {s e : ExprK K} {acc : List (ExprK K)} : s ∈ ExprK.ins e acc ↔ s ∈ acc ∨ s = e := by
  unfold ExprK.ins; split_ifs with h
  · exact ⟨Or.inl, fun h' => h'.elim id (fun h'' => h'' ▸ h)⟩
  · simp

theorem mem_postG {s : ExprK K} (e : ExprK K) :
    ∀ acc : List (ExprK K), s ∈ e.post acc ↔ s ∈ acc ∨ s ∈ e.allSub := by
  induction e with
  | x => intro acc; simp [ExprK.post, ExprK.allSub, mem_insG]
  | cst c => intro acc; simp [ExprK.post, ExprK.allSub, mem_insG]
  | add a b iha ihb => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ihb, iha, List.mem_append, List.mem_singleton]; tauto
  | mul a b iha ihb => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ihb, iha, List.mem_append, List.mem_singleton]; tauto
  | neg a ih => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ih, List.mem_append, List.mem_singleton]; tauto
  | inv a ih => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ih, List.mem_append, List.mem_singleton]; tauto
  | zpow a k ih => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ih, List.mem_append, List.mem_singleton]; tauto
  | exp a ih => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ih, List.mem_append, List.mem_singleton]; tauto
  | log a ih => intro acc; simp only [ExprK.post, ExprK.allSub, mem_insG, ih, List.mem_append, List.mem_singleton]; tauto

theorem mem_subtermsG {s e : ExprK K} : s ∈ e.subterms ↔ s ∈ e.allSub := by
  rw [ExprK.subterms, mem_postG]; simp

theorem mem_allSub_selfG (e : ExprK K) : e ∈ e.allSub := by
  cases e <;> simp [ExprK.allSub]

theorem allSub_transG {s e' : ExprK K} (hs : s ∈ e'.allSub) : ∀ {e : ExprK K}, e' ∈ e.allSub → s ∈ e.allSub
  | .x, h | .cst _, h => by simp [ExprK.allSub] at h; subst h; exact hs
  | .add a b, h | .mul a b, h => by
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with (h | h) | rfl
    · exact .inl (.inl (allSub_transG hs h))
    · exact .inl (.inr (allSub_transG hs h))
    · simpa only [ExprK.allSub, List.mem_append, List.mem_singleton] using hs
  | .neg a, h | .inv a, h | .zpow a _, h | .exp a, h | .log a, h => by
    simp only [ExprK.allSub, List.mem_append, List.mem_singleton] at h ⊢
    rcases h with h | rfl
    · exact .inl (allSub_transG hs h)
    · simpa only [ExprK.allSub, List.mem_append, List.mem_singleton] using hs

theorem subG_trans {s a e : ExprK K} (hs : s ∈ a.subterms) (ha : a ∈ e.subterms) : s ∈ e.subterms := by
  rw [mem_subtermsG] at *
  exact allSub_transG hs ha
theorem selfG (e : ExprK K) : e ∈ e.subterms := mem_subtermsG.2 (mem_allSub_selfG e)
theorem subG_add_left {s a b : ExprK K} (h : s ∈ a.subterms) : s ∈ (ExprK.add a b).subterms := by
  rw [mem_subtermsG] at *; simp only [ExprK.allSub, List.mem_append]; exact .inl (.inl h)
theorem subG_add_right {s a b : ExprK K} (h : s ∈ b.subterms) : s ∈ (ExprK.add a b).subterms := by
  rw [mem_subtermsG] at *; simp only [ExprK.allSub, List.mem_append]; exact .inl (.inr h)
theorem subG_mul_left {s a b : ExprK K} (h : s ∈ a.subterms) : s ∈ (ExprK.mul a b).subterms := by
  rw [mem_subtermsG] at *; simp only [ExprK.allSub, List.mem_append]; exact .inl (.inl h)
theorem subG_mul_right {s a b : ExprK K} (h : s ∈ b.subterms) : s ∈ (ExprK.mul a b).subterms := by
  rw [mem_subtermsG] at *; simp only [ExprK.allSub, List.mem_append]; exact .inl (.inr h)
theorem subG_unary {s a : ExprK K} {f : ExprK K → ExprK K} (hf : (f a).allSub = a.allSub ++ [f a])
    (h : s ∈ a.subterms) : s ∈ (f a).subterms := by
  rw [mem_subtermsG] at *; rw [hf]; exact List.mem_append_left _ h

/-- What `kbridgeκ` proves of a subterm. -/
def GoodLκ (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (s : ExprK K) : Prop :=
  s.Defined ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalκ κ L s) z₀,
    s.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) = mk z₀ (cvalκ κ L s) hF.meromorphicAt

theorem kbridgeκ_sub (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (e : ExprK K)
    (hk : KHypsκ κ e z₀ L D) : ∀ s, s ∈ e.subterms → GoodLκ κ z₀ L D s := by
  obtain ⟨hL, hnz, hexp, hlogA⟩ := hk
  intro s
  induction s with
  | x => intro _; exact ⟨trivial, analyticAt_id, rfl⟩
  | cst c => intro _; exact ⟨trivial, analyticAt_const, rfl⟩
  | add a b iha ihb =>
    intro hs
    obtain ⟨da, ha, ea⟩ := iha (subG_trans (subG_add_left (selfG a)) hs)
    obtain ⟨db, hb, eb⟩ := ihb (subG_trans (subG_add_right (selfG b)) hs)
    exact ⟨⟨da, db⟩, ha.add hb, by simp only [ExprK.eval, ea, eb, mk_add]; rfl⟩
  | mul a b iha ihb =>
    intro hs
    obtain ⟨da, ha, ea⟩ := iha (subG_trans (subG_mul_left (selfG a)) hs)
    obtain ⟨db, hb, eb⟩ := ihb (subG_trans (subG_mul_right (selfG b)) hs)
    exact ⟨⟨da, db⟩, ha.mul hb, by simp only [ExprK.eval, ea, eb, mk_mul]; rfl⟩
  | neg a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subG_trans (subG_unary (f := .neg) rfl (selfG a)) hs)
    exact ⟨da, ha.neg, by simp only [ExprK.eval, ea, mk_neg]; rfl⟩
  | inv a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subG_trans (subG_unary (f := .inv) rfl (selfG a)) hs)
    have h0 : cvalκ κ L a z₀ ≠ 0 := hnz a (List.mem_filterMap.2 ⟨.inv a, hs, rfl⟩)
    refine ⟨⟨da, ?_⟩, ha.inv h0, ?_⟩
    · rw [ea]; exact mk_ne_zero _ ha h0
    · simp only [ExprK.eval, ea]; exact mk_inv _ ha h0
  | zpow a k ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subG_trans (subG_unary (f := (.zpow · k)) rfl (selfG a)) hs)
    have hk : 0 ≤ k ∨ cvalκ κ L a z₀ ≠ 0 := by
      by_cases hk : k < 0
      · exact .inr (hnz a (List.mem_filterMap.2 ⟨.zpow a k, hs, by simp [hk]⟩))
      · exact .inl (by omega)
    obtain ⟨hFk, ek⟩ := mk_zpowC ha k hk
    refine ⟨⟨da, fun hk' => ?_⟩, hFk, ?_⟩
    · rw [ea]; exact mk_ne_zero _ ha (hk.resolve_left (by omega))
    · simp only [ExprK.eval, ea]; exact ek
  | exp a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subG_trans (subG_unary (f := .exp) rfl (selfG a)) hs)
    have hmem := hexp a hs ha
    refine ⟨⟨da, ?_⟩, ha.cexp, ?_⟩
    · show a.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∈ D.A
      rw [ea]; exact hmem
    · show expAn z₀ (a.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀)) = _
      rw [ea, expAn_mk ha]; rfl
  | log a ih =>
    intro hs
    obtain ⟨da, ha, ea⟩ := ih (subG_trans (subG_unary (f := .log) rfl (selfG a)) hs)
    obtain ⟨hLa, hEL⟩ := hL a hs
    have hmem := hlogA a hs hLa
    obtain ⟨hP, hLg⟩ := D.Lg_mk hLa hmem
    have heq : mk z₀ (Complex.exp ∘ L a) hLa.cexp.meromorphicAt =
        mk z₀ (cvalκ κ L a) ha.meromorphicAt :=
      (mk_eq_mk _ _ _).2 (by filter_upwards [nhdsWithin_le_nhds hEL] with z hz; exact hz)
    refine ⟨⟨da, ?_⟩, hLa, ?_⟩
    · show a.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∈ D.P
      rw [ea, ← heq]; exact hP
    · show D.Lg (a.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀)) = _
      rw [ea, ← heq, hLg]; rfl

theorem kbridgeκ_proof (κ : K →+* ℂ) (z₀ : ℂ) (L : ExprK K → ℂ → ℂ) (D : ExpDomain z₀) (e : ExprK K)
    (hk : KHypsκ κ e z₀ L D) :
    e.Defined ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) ∧ ∃ hF : AnalyticAt ℂ (cvalκ κ L e) z₀,
      e.eval ((algebraMap ℂ (M z₀)).comp κ) D.toExpLog (X z₀) = mk z₀ (cvalκ κ L e) hF.meromorphicAt :=
  kbridgeκ_sub κ z₀ L D e hk e (selfG e)

end Risch.Analytic.QI
